import SpecializingHK.PaperIII.Section3.UltraAuxB
import SpecializingHK.PaperIII.Section3.Uniform
import SpecializingHK.PaperIII.Section3.UltraAuxCode
import SpecializingHK.PaperIII.Section3.UltraAuxC
import SpecializingHK.PaperIII.Section3.UltraAuxKCC
import SpecializingHK.PaperIII.Section3.UltraAuxUnit
import SpecializingHK.PaperIII.Section3.UltraAuxConv
import Mathlib.ModelTheory.Ultraproducts

/-!
# Paper III, Proposition 3.8: ultraproducts

Let `𝒰` be an ultrafilter containing `𝔉`, and choose `ψ_L ∈ Ψ_L`. The ultraproduct `L* = ∏_𝒰 L` with
`ϖ* = (ϖ_L)` is a model of `HEN₀`; by Lemma I.4.1 it is a henselian substructure of a model of `ACVF`. There are
ring homomorphisms `sp* : KRC_{L*} → ∏_𝒰 ℝ` and `sp* : KCC_{L*} → ∏_𝒰 ℂ`, computed by the volumes and the character
sums in the factors, whose composition with `KRC_{𝕊_ϖ} → KRC_{L*}` and `KCC_{𝕊_ϖ} → KCC_{L*}` is the image of `sp`.

Encodings.
* The local fields of the ultraproduct are a family `Lf : I → 𝔏` over an index type `I` (every ultraproduct of
  members of `𝔏` is one of these up to isomorphism), and "`𝒰` contains `𝔉`" is
  `∀ N, {i | p_{L_i} > N} ∈ 𝒰`. `∏_𝒰 ℝ` is `Filter.Germ 𝒰 ℝ`.
* `L*` is given by an `UltraPresentation`: an `L_RV`-structure `K` with a point, representatives in `∏_i L_i`, and
  Łoś's theorem; Mathlib's ultraproduct is one (`exists_ultraPresentation`).
* `L*` is placed by a henselian realization `R` (Lemma I.4.1 and the replacement of `𝕌`: paper I's
  `exists_henRealization`) with an isomorphism `e : L* ≅ 𝕄 = R.base`; `KRC_{L*}` and `KCC_{L*}` are formed over
  `𝕄`, and `𝕊_ϖ ⊆ 𝕄` in the same ambient model.
* Objects over `L*` are given by quantifier-free codes at a tuple `m*` of `VF(𝕄)` (every element of `𝕄` is
  definable from `VF`-points, as `𝕄` is `VF`-generated); `m_L` are representatives of `e⁻¹(m*)`.

Item S of the plan (`aleph1Saturated`): a countably incomplete ultraproduct of countably many structures in a
countable language is `ℵ₁`-saturated (Chang–Keisler, *Model Theory*, 3rd ed., Theorem 6.1.1).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open Classical FirstOrder FirstOrder.Language MeasureTheory
open scoped ENNReal
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open DiamondIntegral.Section2 (VF vfValue)
open DiamondIntegral.Section6 DiamondIntegral.Section7
open FourierSection2 FourierSection3.Bdd

namespace SpecializingHK.PaperIII.Section3

open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section4 SpecializingHK.PaperI.Section5
open SpecializingHK.PaperII.Section5 (Psi)

/-- **An ultraproduct of a family of pointed local fields**: an `L_RV`-structure `K` with a point `ϖK`,
representatives in `∏_i L_i` (surjective onto the classes modulo `𝒰`), and Łoś's theorem for `L_RV(ϖ)`-formulas. -/
structure UltraPresentation {I : Type} (Lf : I → PointedLocalField) (𝒰 : Ultrafilter I) (K : Type)
    [LRV.Structure K] (ϖK : K) where
  rep : K → ∀ i, (Lf i).K
  rep_surj : ∀ x : ∀ i, (Lf i).K, ∃ y : K, ∀ᶠ i in (𝒰 : Filter I), rep y i = x i
  los : ∀ {α : Type} (φ : LRVpt.Formula α) (v : α → K),
    Holds ϖK φ v ↔ ∀ᶠ i in (𝒰 : Filter I), Holds (Lf i).pt φ (fun a => rep (v a) i)

variable {I : Type} (Lf : I → PointedLocalField) (𝒰 : Ultrafilter I)

private theorem pointed_reduct_eq (M : Type) [S : LRVpt.Structure M] :
    letI := incl.reduct M
    let ϖ : M := LRV.con ()
    (inferInstance : LRVpt.Structure (Pointed M ϖ)) = S := by
  cases S with
  | mk f r =>
    change Structure.mk _ _ = Structure.mk f r
    apply Structure.ext
    · funext n F x
      cases F with
      | inl F => rfl
      | inr F =>
        cases n with
        | zero =>
          cases F
          exact congrArg (f (n := 0) (Sum.inr ())) (Subsingleton.elim _ x)
        | succ n => exact isEmptyElim F
    · funext n R x
      cases R with
      | inl R => rfl
      | inr R => exact isEmptyElim R

/-- Mathlib's ultraproduct is an ultraproduct presentation. -/
theorem exists_ultraPresentation :
    ∃ (K : Type) (_ : LRV.Structure K) (ϖK : K), Nonempty (UltraPresentation Lf 𝒰 K ϖK) := by
  let F (i : I) := Pointed (Lf i).K (Lf i).pt
  let _ : ∀ i, LRVpt.Structure (F i) := fun i =>
    inferInstanceAs (LRVpt.Structure (Pointed (Lf i).K (Lf i).pt))
  let _ : ∀ i, Nonempty (F i) := fun i => ⟨(Lf i).pt⟩
  let K := (𝒰 : Filter I).Product F
  let S : LRVpt.Structure K := Ultraproduct.structure
  let _ : LRV.Structure K := incl.reduct K
  let ϖ : K := LRV.con ()
  have hS : (inferInstance : LRVpt.Structure (Pointed K ϖ)) = S := pointed_reduct_eq K
  refine ⟨K, inferInstance, ϖ, ⟨{
    rep := fun x => Quotient.out x
    rep_surj := ?_
    los := ?_
  }⟩⟩
  · intro x
    let y : K := @Quotient.mk' _ ((𝒰 : Filter I).productSetoid F) x
    exact ⟨y, Quotient.exact (Quotient.out_eq' y)⟩
  · intro α φ v
    calc
      Holds ϖ φ v ↔ @Formula.Realize LRVpt K S α φ v :=
        (congrArg (fun T => @Formula.Realize LRVpt K T α φ v) hS).to_iff
      _ ↔ _ := by
        have hv : (fun a => (@Quotient.mk' _ ((𝒰 : Filter I).productSetoid F)
            (Quotient.out (v a)) : K)) = v :=
          funext fun a => Quotient.out_eq' (v a)
        simpa only [hv, Holds] using
          (Ultraproduct.realize_formula_cast (M := F) (u := 𝒰) φ fun a => Quotient.out (v a))

/-- **`L* ⊨ HEN₀`** when `𝒰` contains `𝔉`. -/
theorem UltraPresentation.models_HEN0 (h𝒰 : ∀ N : ℕ, {i | N < (Lf i).p} ∈ 𝒰) {K : Type}
    [LRV.Structure K] {ϖK : K} (P : UltraPresentation Lf 𝒰 K ϖK) : ModelsTheory ϖK HEN0 := by
  change Pointed K ϖK ⊨ HEN0
  refine ⟨fun σ hσ => ?_⟩
  apply (P.los σ default).2
  have hsentence (i : I) :
      Holds (Lf i).pt σ (fun a => P.rep ((default : Empty → K) a) i) ↔
        Pointed (Lf i).K (Lf i).pt ⊨ σ := by
    change Formula.Realize (M := Pointed (Lf i).K (Lf i).pt) σ _ ↔
      Formula.Realize (M := Pointed (Lf i).K (Lf i).pt) σ default
    exact (congrArg (Formula.Realize (M := Pointed (Lf i).K (Lf i).pt) σ)
      (Subsingleton.elim _ _)).to_iff
  simp only [hsentence]
  rcases hσ with hσ | ⟨p, hp, rfl⟩
  · exact Filter.Eventually.of_forall fun i => (PointedLocalField.models_HEN (Lf i)).realize_of_mem σ hσ
  · exact (show ∀ᶠ i in (𝒰 : Filter I), p < (Lf i).p from h𝒰 p).mono
      (fun i hi => PointedLocalField.models_chi (Lf i) hp (ne_of_lt hi))

/-- **Item S** (Chang–Keisler, *Model Theory*, 3rd ed., Theorem 6.1.1): an ultraproduct over an ultrafilter
containing `𝔉` (hence countably incomplete) of members of `𝔏` (countable language) is `ℵ₁`-saturated. -/
theorem UltraPresentation.aleph1Saturated (h𝒰 : ∀ N : ℕ, {i | N < (Lf i).p} ∈ 𝒰) {K : Type}
    [LRV.Structure K] {ϖK : K} (P : UltraPresentation Lf 𝒰 K ϖK) : Aleph1Saturated ϖK := by
  classical
  intro A g hA p hp
  let : Countable A := Cardinal.mk_le_aleph0_iff.mp (Order.lt_succ_iff.mp hA)
  by_cases hne : p.Nonempty
  · obtain ⟨φ, rfl⟩ := (Set.to_countable p).exists_eq_range hne
    let atCoordinate (n : ℕ) (i : I) (x : (Lf i).K) : Prop :=
      Holds (Lf i).pt (φ n) (Sum.elim (fun a => P.rep (g a) i) (fun _ => x))
    have realizes_iff (n : ℕ) (x : K) (f : ∀ i, (Lf i).K)
        (hf : ∀ᶠ i in (𝒰 : Filter I), P.rep x i = f i) :
        Holds ϖK (φ n) (Sum.elim g (fun _ => x)) ↔
          ∀ᶠ i in (𝒰 : Filter I), atCoordinate n i (f i) := by
      refine (P.los (φ n) _).trans (Filter.eventually_congr ?_)
      filter_upwards [hf] with i hi
      have hv :
          (fun a : A ⊕ Unit => P.rep (Sum.elim g (fun _ => x) a) i) =
            Sum.elim (fun a => P.rep (g a) i) (fun _ => f i) := by
        funext a
        cases a
        · rfl
        · exact hi
      exact (congrArg (Holds (Lf i).pt (φ n)) hv).to_iff
    have hfin (n : ℕ) : ∃ x : K, ∀ j ∈ Finset.range (n + 1),
        Holds ϖK (φ j) (Sum.elim g (fun _ => x)) := by
      let s := (Finset.range (n + 1)).image φ
      obtain ⟨x, hx⟩ := hp s s.finite_toSet (by
        intro θ hθ
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hθ
        exact ⟨j, rfl⟩)
      exact ⟨x, fun j hj => hx (φ j) (Finset.mem_image.mpr ⟨j, hj, rfl⟩)⟩
    choose x hx using hfin
    let good (n : ℕ) (i : I) := ∀ j ∈ Finset.range (n + 1),
      atCoordinate j i (P.rep (x n) i)
    have hgood (n : ℕ) : ∀ᶠ i in (𝒰 : Filter I), good n i := by
      apply (Filter.eventually_all_finset _).mpr
      intro j hj
      exact (realizes_iff j (x n) (P.rep (x n)) (Filter.Eventually.of_forall fun _ => rfl)).mp
        (hx n j hj)
    -- Each residue characteristic bounds the search at that coordinate.
    let choices (i : I) := (Finset.range (Lf i).p).filter (fun n => good n i)
    let f (i : I) : (Lf i).K :=
      if h : (choices i).Nonempty then P.rep (x ((choices i).max' h)) i else (Lf i).pt
    obtain ⟨y, hy⟩ := P.rep_surj f
    refine ⟨y, ?_⟩
    rintro θ ⟨n, rfl⟩
    apply (realizes_iff n y f hy).mpr
    filter_upwards [h𝒰 n, hgood n] with i hi hgi
    have hn : n ∈ choices i := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hgi⟩
    have hne : (choices i).Nonempty := ⟨n, hn⟩
    have hmax := (Finset.mem_filter.mp ((choices i).max'_mem hne)).2
    have hnmax := (choices i).le_max' n hn
    simpa only [f, dite_eq_left hne] using
      hmax n (Finset.mem_range.mpr (Nat.lt_succ_of_le hnmax))
  · exact ⟨ϖK, fun θ hθ => (hne ⟨θ, hθ⟩).elim⟩

theorem tendsto_ultra (h𝒰 : ∀ N : ℕ, {i | N < (Lf i).p} ∈ 𝒰) :
    Filter.Tendsto Lf (𝒰 : Filter I) largeP := by
  rw [largeP, Filter.tendsto_iInf]
  exact fun N => Filter.tendsto_principal.mpr (h𝒰 N)

/-- The image in `∏_𝒰 ℝ` of a germ along `𝔉`. -/
def toUltra (h𝒰 : ∀ N : ℕ, {i | N < (Lf i).p} ∈ 𝒰) (g : Filter.Germ largeP ℝ) :
    Filter.Germ (𝒰 : Filter I) ℝ :=
  g.compTendsto Lf (tendsto_ultra Lf 𝒰 h𝒰)

section Certificates

variable {K : Type} [LRV.Structure K] {ϖK : K} (P : UltraPresentation Lf 𝒰 K ϖK)

/-- A valued-field element has representatives in the valued-field sort almost everywhere. -/
theorem UltraPresentation.exists_vfRep (a : K) (ha : iVF a) :
    ∃ f : ∀ i, (Lf i).carrier, ∀ᶠ i in (𝒰 : Filter I), P.rep a i = Sum.inl (f i) := by
  let φ := PtTerm.isVF (Term.var ())
  have h (T : Type) [LRV.Structure T] (w x : T) :
      Holds w φ (fun _ : Unit => x) ↔ iVF x :=
    Formula.realize_rel₁ (L := LRVpt) (M := Pointed T w)
      (R := Sum.inl Rel.memVF) (t := Term.var ())
  have hf := (P.los φ (fun _ => a)).mp ((h K ϖK a).mpr ha)
  let f (i : I) : (Lf i).carrier := Sum.elim id (fun _ => 0) (P.rep a i)
  refine ⟨f, hf.mono fun i hi => ?_⟩
  have hi' : iVF (P.rep a i) := (h _ _ _).mp hi
  obtain ⟨x, hx⟩ := ACVFQE.Models.ConcreteValued.of_vf (vL (Lf i).carrier) _ hi'
  simp [f, hx]

/-- A sequence of finite valued-field tuples represents a tuple in the valued-field sort. -/
theorem UltraPresentation.lift_vfTuple {n : ℕ} (aL : ∀ i, Fin n → (Lf i).carrier) :
    ∃ a : Fin n → K, (∀ j, iVF (a j)) ∧
      ∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (a j) i = Sum.inl (aL i j) := by
  choose a ha using fun j => P.rep_surj (fun i => Sum.inl (aL i j))
  refine ⟨a, fun j => ?_, ha⟩
  let φ := PtTerm.isVF (Term.var ())
  have h (T : Type) [LRV.Structure T] (w x : T) :
      Holds w φ (fun _ : Unit => x) ↔ iVF x :=
    Formula.realize_rel₁ (L := LRVpt) (M := Pointed T w)
      (R := Sum.inl Rel.memVF) (t := Term.var ())
  apply (h K ϖK (a j)).mp
  apply (P.los φ _).mpr
  filter_upwards [ha j] with i hi
  exact (h _ _ _).mpr (hi ▸ ACVFQE.Models.ConcreteValued.vf_inl (vL (Lf i).carrier) (aL i j))

/-- Representatives commute almost everywhere with evaluation of terms in the reduct. -/
theorem UltraPresentation.eventually_term {α : Type} (t : LRV.Term α) (v : α → K) :
    ∀ᶠ i in (𝒰 : Filter I), P.rep (t.realize v) i =
      t.realize (fun a => P.rep (v a) i) := by
  let φ : LRV.Formula (α ⊕ Unit) := Term.equal (Term.var (Sum.inr ())) (t.relabel Sum.inl)
  have ht (T : Type) [LRV.Structure T] (pt : T) (z : α → T) (y : T) :
      Holds pt (incl.onFormula φ) (Sum.elim z (fun _ => y)) ↔ y = t.realize z := by
    change (incl.onFormula φ).Realize (M := Pointed T pt) _ ↔ _
    rw [LHom.realize_onFormula]
    simp only [φ, Formula.realize_equal, Term.realize_var, Term.realize_relabel]
    rfl
  have h := (P.los (incl.onFormula φ) _).mp ((ht K ϖK v (t.realize v)).mpr rfl)
  filter_upwards [h] with i hi
  apply (ht (Lf i).K (Lf i).pt (fun a => P.rep (v a) i) (P.rep (t.realize v) i)).mp
  have hv : (fun a => P.rep (Sum.elim v (fun _ : Unit => t.realize v) a) i) =
      Sum.elim (fun a => P.rep (v a) i) (fun _ => P.rep (t.realize v) i) := by
    funext a
    cases a <;> rfl
  exact hv ▸ hi

variable (R : HenRealization) (e : K ≃[LRV] R.base)

/-- Transfer a certificate at a finite valued-field tuple through the pointed isomorphism and Łoś's theorem. -/
theorem UltraPresentation.eventually_of_certified (he : e ϖK = R.basePt)
    {p : ℕ} (s : Fin p ⊕ Fin 0 → R.base)
    {Q : LocalProperty p 0} (hQ : CertifiedAt Q R.basePt s)
    (mL : ∀ i, Fin p → (Lf i).carrier)
    (hmL : ∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm (s (Sum.inl j))) i = Sum.inl (mL i j)) :
    ∀ᶠ i in (𝒰 : Filter I), Q (Lf i) (mL i) Fin.elim0 := by
  obtain ⟨Θ, hcert, hΘ⟩ := hQ
  have h : Holds ϖK Θ (e.symm ∘ s) := by
    apply (holds_equiv e Θ _).mp
    have hs : e ∘ (e.symm ∘ s) = s := funext fun a => e.apply_symm_apply (s a)
    rwa [he, hs]
  have hall : ∀ᶠ i in (𝒰 : Filter I), ∀ j, P.rep (e.symm (s (Sum.inl j))) i = Sum.inl (mL i j) :=
    Filter.eventually_all.mpr hmL
  filter_upwards [(P.los Θ _).mp h, hall] with i hi hMi
  apply hcert (Lf i) (mL i) Fin.elim0
  have hass : (fun a => P.rep ((e.symm ∘ s) a) i) = (Lf i).assign (mL i) Fin.elim0 := by
    funext a
    rcases a with j | j
    · exact hMi j
    · exact j.elim0
  unfold PointedLocalField.HoldsAt
  rwa [← hass]

/-- Transfer a local assertion uniformly by lifting a putative sequence of counterexamples. -/
theorem UltraPresentation.eventually_forall_vf {n : ℕ} (Q : ∀ i, (Fin n → (Lf i).carrier) → Prop)
    (hQ : ∀ (b : Fin n → VF R.M) (hb : ∀ j, (b j).val ∈ R.S.base)
      (bL : ∀ i, Fin n → (Lf i).carrier),
      (∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(b j).val, hb j⟩) i = Sum.inl (bL i j)) →
      ∀ᶠ i in (𝒰 : Filter I), Q i (bL i)) :
    ∀ᶠ i in (𝒰 : Filter I), ∀ b, Q i b := by
  by_contra h
  have hbad : ∀ᶠ i in (𝒰 : Filter I), ∃ b, ¬ Q i b := by
    simpa only [not_forall] using (𝒰.eventually_not.mpr h)
  let bL (i : I) : Fin n → (Lf i).carrier := if h : ∃ b, ¬ Q i b then h.choose else 0
  obtain ⟨a, ha, haL⟩ := P.lift_vfTuple Lf 𝒰 bL
  let b (j : Fin n) : VF R.M := ⟨(e (a j)).val,
    (map_iVF R.S.base.subtype _).mpr ((map_iVF e.toEmbedding _).mpr (ha j))⟩
  have hb (j : Fin n) : (b j).val ∈ R.S.base := (e (a j)).property
  have hrep j : ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(b j).val, hb j⟩) i = Sum.inl (bL i j) := by
    change ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm (e (a j))) i = Sum.inl (bL i j)
    rw [e.symm_apply_apply]
    exact haL j
  have hall : ∀ᶠ i in (𝒰 : Filter I), False := by
    filter_upwards [hQ b hb bL hrep, hbad] with i hi hbad_i
    exact hbad_i.choose_spec (by simpa only [bL, dite_eq_left hbad_i] using hi)
  exact Filter.NeBot.ne inferInstance (Filter.eventually_false_iff_eq_bot.mp hall)

private def subTerm : LRV.Term (Fin 2) :=
  Term.func Fn.vfAdd ![Term.var 0, Term.func Fn.vfNeg ![Term.var 1] ]

private theorem realize_subTerm {T : Type} [LRV.Structure T] (v : Fin 2 → T) :
    subTerm.realize v = iVFAdd (v 0) (iVFNeg (v 1)) := by
  rw [show subTerm = Functions.apply₂ (L := LRV) Fn.vfAdd (Term.var 0)
      (Functions.apply₁ (L := LRV) Fn.vfNeg (Term.var 1)) from rfl,
    Term.realize_functions_apply₂, Term.realize_functions_apply₁]
  rfl

/-- The representatives of a difference can be taken to be the differences of representatives. -/
theorem UltraPresentation.eventually_sub (a b : VF R.M) (ha : a.val ∈ R.S.base) (hb : b.val ∈ R.S.base)
    (aL bL : ∀ i, (Lf i).carrier)
    (haL : ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨a.val, ha⟩) i = Sum.inl (aL i))
    (hbL : ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨b.val, hb⟩) i = Sum.inl (bL i)) :
    ∃ hab : (a - b).val ∈ R.S.base,
      ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(a - b).val, hab⟩) i = Sum.inl (aL i - bL i) := by
  let v : Fin 2 → K := ![e.symm ⟨a.val, ha⟩, e.symm ⟨b.val, hb⟩]
  let g := R.S.base.subtype.comp e.toEmbedding
  have hg : g ∘ v = ![a.val, b.val] := by
    funext j
    fin_cases j
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨a.val, ha⟩)
    · exact congrArg Subtype.val (e.apply_symm_apply ⟨b.val, hb⟩)
  have hv := HomClass.realize_term g (v := v) (t := subTerm)
  rw [hg, realize_subTerm] at hv
  have hg' : g (subTerm.realize v) = (e (subTerm.realize v)).val := rfl
  have hv' : iVFAdd a.val (iVFNeg b.val) = (e (subTerm.realize v)).val := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, hg'] using hv
  have hab : (a - b).val = (e (subTerm.realize v)).val :=
    (FourierSection4.Bdd.sub_val_eq a b).trans hv'
  refine ⟨hab.symm ▸ (e (subTerm.realize v)).property, ?_⟩
  have heq : e.symm ⟨(a - b).val, hab.symm ▸ (e (subTerm.realize v)).property⟩ = subTerm.realize v := by
    apply e.injective
    rw [e.apply_symm_apply]
    exact Subtype.ext hab
  rw [heq]
  filter_upwards [P.eventually_term Lf 𝒰 subTerm v, haL, hbL] with i hi ha_i hb_i
  rw [hi, realize_subTerm]
  change iVFAdd (P.rep (e.symm ⟨a.val, ha⟩) i) (iVFNeg (P.rep (e.symm ⟨b.val, hb⟩) i)) = _
  rw [ha_i, hb_i, ACVFQE.Models.ConcreteValued.vfNeg_eq, ACVFQE.Models.ConcreteValued.vfAdd_eq,
    sub_eq_add_neg]

end Certificates

section RealSpecialization

open SpecializingHK.PaperII.Section5.CertificateCodes

variable {K : Type} [LRV.Structure K] {ϖK : K} {Lf 𝒰}
  (P : UltraPresentation Lf 𝒰 K ϖK) (R : HenRealization) (e : K ≃[LRV] R.base)

private abbrev UltraObject (k : ℕ) := DiamondCategory.VFObject (R.S.base : Set R.M) k

private structure VFCoordinates where
  p : ℕ
  param : Fin p → VF R.M
  mem : ∀ j, (param j).val ∈ R.S.base
  localParam : ∀ i, Fin p → (Lf i).carrier
  rep : ∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(param j).val, mem j⟩) i =
    Sum.inl (localParam i j)

variable {P R e} in
private def VFCoordinates.assign (t : VFCoordinates P R e) : Fin t.p ⊕ Fin 0 → R.base :=
  Sum.elim (fun j => ⟨(t.param j).val, t.mem j⟩) Fin.elim0

variable {P R e} in
private theorem VFCoordinates.sorted (t : VFCoordinates P R e) : IsSorted t.assign := by
  refine ⟨fun j => ?_, fun j => j.elim0⟩
  exact (map_iVF R.S.base.subtype (t.assign (Sum.inl j))).mp (t.param j).property

variable {P R e} in
private theorem VFCoordinates.assign_val (t : VFCoordinates P R e) :
    Subtype.val ∘ t.assign = vfAssign t.param := by
  funext a
  rcases a with j | j
  · rfl
  · exact j.elim0

variable {P R e} in
private def VFCoordinates.volume (t : VFCoordinates P R e) {k : ℕ} (c : VFCode t.p 0 k) :
    Filter.Germ (𝒰 : Filter I) ℝ :=
  ↑(fun i => qInvSqrt (Lf i).carrier ^ k * (c.volL (Lf i) (t.localParam i) Fin.elim0).toReal)

private structure UltraObjectCode {k : ℕ} (X : UltraObject R k) where
  coordinates : VFCoordinates P R e
  code : VFCode coordinates.p 0 k
  qf : code.IsQF
  realizes : code.Realizes R (vfAssign coordinates.param)
    (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X)

/-- A finite collection of object codes can be read on a single tuple of parameters. -/
private theorem commonObjectCodes {J : Type} [Fintype J] {k : J → ℕ}
    {X : (j : J) → UltraObject R (k j)} (D : (j : J) → UltraObjectCode P R e (X j)) :
    ∃ t : VFCoordinates P R e, ∃ c : (j : J) → VFCode t.p 0 (k j),
      (∀ j, (c j).IsQF) ∧
      (∀ j, (c j).Realizes R (vfAssign t.param)
        (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (X j))) ∧
      ∀ j, t.volume (c j) = (D j).coordinates.volume (D j).code := by
  let J' := Σ j, Fin (D j).coordinates.p
  let f : J' ≃ Fin (Fintype.card J') := Fintype.equivFin J'
  let t : VFCoordinates P R e :=
    { p := Fintype.card J'
      param := fun a => (D (f.symm a).1).coordinates.param (f.symm a).2
      mem := fun a => (D (f.symm a).1).coordinates.mem (f.symm a).2
      localParam := fun i a => (D (f.symm a).1).coordinates.localParam i (f.symm a).2
      rep := fun a => (D (f.symm a).1).coordinates.rep (f.symm a).2 }
  let relabel (j : J) : Fin (D j).coordinates.p ⊕ Fin 0 → Fin t.p ⊕ Fin 0 :=
    Sum.map (fun a => f ⟨j, a⟩) id
  refine ⟨t, fun j => relabelParams (D j).code (relabel j),
    fun j => relabelParams_qf (D j).qf _, ?_, ?_⟩
  · intro j
    apply relabelParams_realizes
    have h : vfAssign t.param ∘ relabel j = vfAssign (D j).coordinates.param := by
      funext a
      rcases a with a | a
      · exact congrArg (fun a : J' => ((D a.1).coordinates.param a.2).val)
          (f.symm_apply_apply ⟨j, a⟩)
      · exact a.elim0
    rw [h]
    exact (D j).realizes
  · intro j
    apply Filter.Germ.coe_eq.mpr
    exact Filter.Eventually.of_forall fun i => by
      change _ * ((relabelParams (D j).code (relabel j)).volL _ _ _).toReal = _
      rw [relabelParams_vol _ _ _ _ _ ((D j).coordinates.localParam i) Fin.elim0]
      funext a
      rcases a with a | a
      · change Sum.inl (t.localParam i (f ⟨j, a⟩)) = Sum.inl ((D j).coordinates.localParam i a)
        exact congrArg (fun a : J' => Sum.inl ((D a.1).coordinates.localParam i a.2))
          (f.symm_apply_apply ⟨j, a⟩)
      · exact a.elim0

variable (he : e ϖK = R.basePt)

include he in
private theorem eventually_bridgeIdentity {r : ℕ} (t : VFCoordinates P R e)
    (k : Fin r → ℕ) (ε : Fin r → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (X : (j : Fin r) → UltraObject R (k j)) (c : (j : Fin r) → VFCode t.p 0 (k j))
    (hc : ∀ j, (c j).IsQF)
    (hX : ∀ j, (c j).Realizes R (vfAssign t.param)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (X j)))
    (hrel : ∑ j, (ε j : Bounded.KRCD R.hc R.G (R.S.base : Set R.M)) *
      Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc (X j)) = 0) :
    ∀ᶠ i in (𝒰 : Filter I), BridgeIdentity k ε c (Lf i) (t.localParam i) Fin.elim0 := by
  have hrealizes j : (c j).Realizes R (Subtype.val ∘ t.assign)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (X j)) := by
    rw [t.assign_val]
    exact hX j
  exact P.eventually_of_certified Lf 𝒰 R e he t.assign
    (bridgeCore R t.assign t.sorted k ε hε c hc X hrealizes hrel) t.localParam t.rep

include he in
/-- A signed relation of normalized classes gives the corresponding relation of volume germs. -/
private theorem volume_relation {r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) (X : (j : Fin r) → UltraObject R (k j))
    (D : (j : Fin r) → UltraObjectCode P R e (X j))
    (hrel : ∑ j, (ε j : Bounded.KRCD R.hc R.G (R.S.base : Set R.M)) *
      Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc (X j)) = 0) :
    ∑ j, (ε j : Filter.Germ (𝒰 : Filter I) ℝ) * (D j).coordinates.volume (D j).code = 0 := by
  obtain ⟨t, c, hc, hX, hvol⟩ := commonObjectCodes P R e D
  simp_rw [← hvol]
  let F : Filter I := 𝒰
  let val (j : Fin r) (i : I) : ℝ :=
    qInvSqrt (Lf i).carrier ^ (k j) * ((c j).volL (Lf i) (t.localParam i) Fin.elim0).toReal
  let coeG : (I → ℝ) →+* Filter.Germ F ℝ := Filter.Germ.coeRingHom F
  change ∑ j, (ε j : Filter.Germ F ℝ) * coeG (val j) = 0
  calc
    _ = coeG (∑ j, (ε j : I → ℝ) * val j) := by simp only [map_sum, map_mul, map_intCast]
    _ = coeG 0 := by
      apply Filter.Germ.coe_eq.mpr
      filter_upwards [eventually_bridgeIdentity P R e he t k ε hε X c hc hX hrel] with i hi
      simpa only [Pi.zero_apply, Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, val, mul_assoc]
        using hi.2
    _ = 0 := map_zero coeG

private theorem objectCode_nonempty {k : ℕ} (X : UltraObject R k) :
    Nonempty (UltraObjectCode P R e X) := by
  obtain ⟨p, m, c, hm, hc, hX⟩ := exists_vfCode_realizing_vf R
    (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X)
  have hVF (j : Fin p) : iVF (e.symm ⟨(m j).val, hm j⟩) := by
    apply (map_iVF e.toEmbedding _).mp
    change iVF (e (e.symm ⟨(m j).val, hm j⟩))
    rw [e.apply_symm_apply]
    exact (map_iVF R.S.base.subtype _).mp (m j).property
  choose mL hrep using fun j => P.exists_vfRep Lf 𝒰 _ (hVF j)
  exact ⟨⟨⟨p, m, hm, fun i j => mL j i, hrep⟩, c, hc, hX⟩⟩

private def selectedObjectCode {k : ℕ} (X : UltraObject R k) : UltraObjectCode P R e X :=
  Classical.choice (objectCode_nonempty P R e X)

private def objectValue {k : ℕ} (X : UltraObject R k) : Filter.Germ (𝒰 : Filter I) ℝ :=
  let D := selectedObjectCode P R e X
  D.coordinates.volume D.code

include he in
private theorem volume_eq_of_class_eq {k : ℕ} {X Y : UltraObject R k}
    (A : UltraObjectCode P R e X) (B : UltraObjectCode P R e Y)
    (h : Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc X) =
      Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc Y)) :
    A.coordinates.volume A.code = B.coordinates.volume B.code := by
  let T : (j : Fin 2) → UltraObject R ((fun _ => k) j) := ![X, Y]
  let D : (j : Fin 2) → UltraObjectCode P R e (T j) :=
    Fin.cases A (Fin.cases B fun j => j.elim0)
  have hε : ∀ j : Fin 2, (![1, -1] : Fin 2 → ℤ) j = 1 ∨ (![1, -1] : Fin 2 → ℤ) j = -1 := by
    intro j
    fin_cases j <;> simp
  have hrel : ∑ j : Fin 2, ((![1, -1] : Fin 2 → ℤ) j : Bounded.KRCD R.hc R.G
      (R.S.base : Set R.M)) * Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc (T j)) = 0 := by
    simp [Fin.sum_univ_two, T, h]
  have heq := volume_relation P R e he (fun _ => k) ![1, -1] hε T D hrel
  simp [Fin.sum_univ_two, ← sub_eq_add_neg, sub_eq_zero] at heq
  exact heq

include he in
private theorem objectValue_eq {k : ℕ} {X : UltraObject R k} (D : UltraObjectCode P R e X) :
    objectValue P R e X = D.coordinates.volume D.code :=
  volume_eq_of_class_eq P R e he (selectedObjectCode P R e X) D rfl

include he in
private theorem objectValue_product {k l : ℕ} (X : UltraObject R k) (Y : UltraObject R l) :
    objectValue P R e (DiamondProduct.VFObject.product R.hc X Y) =
      objectValue P R e X * objectValue P R e Y := by
  let n : Bool → ℕ := Bool.rec k l
  let T : (j : Bool) → UltraObject R (n j) := Bool.rec X Y
  obtain ⟨t, c, hc, hT, hvol⟩ := commonObjectCodes P R e (fun j => selectedObjectCode P R e (T j))
  let A : VFCode t.p 0 k := c false
  let B : VFCode t.p 0 l := c true
  have hp : (A.prod B).Realizes R (vfAssign t.param) (Corollary727.forgetMVF
      R.S.toGammaGroundContext R.hc (DiamondProduct.VFObject.product R.hc X Y)) := by
    rw [forgetMVF_product]
    exact prod_realizes R (hT false) (hT true)
  rw [objectValue_eq P R e he ⟨t, A.prod B, VFCode.prod_isQF (hc false) (hc true), hp⟩]
  change t.volume (A.prod B) = objectValue P R e X * objectValue P R e Y
  have hleft : t.volume A = objectValue P R e X := hvol false
  have hright : t.volume B = objectValue P R e Y := hvol true
  rw [← hleft, ← hright]
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun i => by
    change qInvSqrt (Lf i).carrier ^ (k + l) * ((A.prod B).volL _ _ _).toReal =
      (qInvSqrt (Lf i).carrier ^ k * (A.volL _ _ _).toReal) *
        (qInvSqrt (Lf i).carrier ^ l * (B.volL _ _ _).toReal)
    rw [volL_prod A B (hc false) (hc true), ENNReal.toReal_mul, pow_add]
    ring

private def emptyCoordinates : VFCoordinates P R e :=
  ⟨0, Fin.elim0, fun j => j.elim0, fun _ => Fin.elim0, fun j => j.elim0⟩

include he in
private theorem objectValue_unit : objectValue P R e (Bounded.pointObject R.hc (R.S.base : Set R.M)) = 1 := by
  let c := mPowCode 0 0 0
  have hc : c.Realizes R (vfAssign (Fin.elim0 : Fin 0 → VF R.M))
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc
        (Bounded.pointObject R.hc (R.S.base : Set R.M))) := by
    refine ⟨rfl, fun _ _ => Formula.realize_top.symm, ?_⟩
    intro w
    exact ⟨Fin.elim0, fun j => j.elim0,
      (Finset.prod_of_isEmpty (f := (Fin.elim0 : Fin 0 → Γ R.M)) _).symm⟩
  rw [objectValue_eq P R e he ⟨emptyCoordinates P R e, c, mPowCode_qf 0, hc⟩]
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun i => by
    change qInvSqrt (Lf i).carrier ^ 0 * (c.volL (Lf i) Fin.elim0 Fin.elim0).toReal = 1
    rw [mPowCode_vol, pow_zero, ENNReal.toReal_one, one_mul]

private def ultraInvariant : DiamondRing.RingInvariant R.G R.hc
    (Bounded.pointObject R.hc (R.S.base : Set R.M)) (Filter.Germ (𝒰 : Filter I) ℝ) where
  value _ := objectValue P R e
  unit := objectValue_unit P R e he
  product _ _ := objectValue_product P R e he
  iso _ X Y h := volume_eq_of_class_eq P R e he (selectedObjectCode P R e X)
    (selectedObjectCode P R e Y) (congrArg (Bounded.toKRC R.hc R.G _)
      (DiamondRing.ringClass_iso _ _ _ h))
  empty k := by
    let X := DiamondGrothendieck.emptyObject (S := (R.S.base : Set R.M)) R.hc k
    let T : (j : Fin 1) → UltraObject R k := fun _ => X
    have h := volume_relation P R e he (fun _ : Fin 1 => k) (fun _ => 1)
      (fun _ => Or.inl rfl) T (fun j => selectedObjectCode P R e (T j)) (by
        simp only [Fin.sum_univ_one, Int.cast_one, one_mul, T, X]
        rw [show Bounded.cls R.hc _ = (0 : Bounded.KD R.hc R.G (R.S.base : Set R.M)) from
          DiamondRing.ringClass_empty _ _ _ k, map_zero])
    simpa [T, X, objectValue] using h
  scissor k U X hX hP := by
    let T : (j : Fin 3) → UltraObject R k :=
      ![DiamondGrothendieck.restrictObject U X hX hP, DiamondGrothendieck.complObject U X hP, U]
    have hε : ∀ j : Fin 3, (![1, 1, -1] : Fin 3 → ℤ) j = 1 ∨ (![1, 1, -1] : Fin 3 → ℤ) j = -1 := by
      intro j
      fin_cases j <;> simp
    have hclass := DiamondRing.ringClass_scissor R.G R.hc
      (Bounded.pointObject R.hc (R.S.base : Set R.M)) U X hX hP
    change Bounded.cls R.hc (T 0) + Bounded.cls R.hc (T 1) = Bounded.cls R.hc (T 2) at hclass
    have hrel : ∑ j : Fin 3, ((![1, 1, -1] : Fin 3 → ℤ) j : Bounded.KRCD R.hc R.G
        (R.S.base : Set R.M)) * Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc (T j)) = 0 := by
      simpa [Fin.sum_univ_three, ← sub_eq_add_neg, sub_eq_zero] using
        congrArg (Bounded.toKRC R.hc R.G _) hclass
    have h := volume_relation P R e he (fun _ => k) ![1, 1, -1] hε T
      (fun j => selectedObjectCode P R e (T j)) hrel
    simpa [Fin.sum_univ_three, T, objectValue, ← sub_eq_add_neg, sub_eq_zero] using h

set_option maxHeartbeats 1000000 in
private theorem ultraLift_u :
    DiamondRing.lift (ultraInvariant P R e he) (Bounded.uD R.hc R.G (R.S.base : Set R.M)) = 1 := by
  let A := Bounded.closedDiscObject R.hc (Bounded.gammaNamed_one R.hc (R.S.base : Set R.M))
  let B := Bounded.openDiscObject R.hc (Bounded.gammaNamed_one R.hc (R.S.base : Set R.M))
  have hparams : vfAssign (Fin.elim0 : Fin 0 → VF R.M) = (noParams : Fin 0 ⊕ Fin 0 → R.M) :=
    Subsingleton.elim _ _
  have hA : codeO.Realizes R (vfAssign (Fin.elim0 : Fin 0 → VF R.M))
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc A) := by
    have h := codeO_realizes R.hc R.S R.ϖ
    rw [hparams]
    exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Γ R.M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  have hB : codeM.Realizes R (vfAssign (Fin.elim0 : Fin 0 → VF R.M))
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc B) := by
    have h := codeM_realizes R.hc R.S R.ϖ
    rw [hparams]
    exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Γ R.M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  have hp : (codeO.prod codeM).Realizes R (vfAssign (Fin.elim0 : Fin 0 → VF R.M))
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (DiamondProduct.VFObject.product R.hc A B)) := by
    rw [forgetMVF_product]
    exact prod_realizes R hA hB
  change DiamondRing.lift (ultraInvariant P R e he) (Bounded.cls R.hc A * Bounded.cls R.hc B) = 1
  rw [show Bounded.cls R.hc A * Bounded.cls R.hc B =
      Bounded.cls R.hc (DiamondProduct.VFObject.product R.hc A B) from
    (DiamondRing.ringClass_product _ _ _ A B).symm, Bounded.cls, DiamondRing.lift_ringClass]
  change objectValue P R e (DiamondProduct.VFObject.product R.hc A B) = 1
  rw [objectValue_eq P R e he ⟨emptyCoordinates P R e, codeO.prod codeM,
    VFCode.prod_isQF codeO_isQF codeM_isQF, hp⟩]
  apply Filter.Germ.coe_eq.mpr
  exact Filter.Eventually.of_forall fun i => by
    let L := Lf i
    change qInvSqrt L.carrier ^ 2 * ((codeO.prod codeM).volL L Fin.elim0 Fin.elim0).toReal = 1
    have hq : (0 : ℝ) < (L.q : ℕ) := by
      exact_mod_cast (Nat.zero_lt_one.trans (one_lt_q L.carrier))
    rw [codeOM_volL, ENNReal.toReal_natCast, pow_two]
    change ((L.q : ℝ) ^ (-(1 / 2 : ℝ)) * (L.q : ℝ) ^ (-(1 / 2 : ℝ))) * (L.q : ℝ) = 1
    rw [← Real.rpow_add hq, show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, inv_mul_cancel₀ hq.ne']

private def ultraSpR : Bounded.KRCD R.hc R.G (R.S.base : Set R.M) →+* Filter.Germ (𝒰 : Filter I) ℝ :=
  Bounded.Dehom.lift _ (DiamondRing.lift (ultraInvariant P R e he)) (ultraLift_u P R e he)

private theorem ultraSpR_cls {p k : ℕ} (X : UltraObject R k) (c : VFCode p 0 k) (hc : c.IsQF)
    (m : Fin p → VF R.M) (hm : ∀ j, (m j).val ∈ R.S.base)
    (hX : c.Realizes R (vfAssign m) (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X))
    (mL : ∀ i, Fin p → (Lf i).carrier)
    (hrep : ∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j)) :
    ultraSpR P R e he (Bounded.toKRC R.hc R.G _ (Bounded.cls R.hc X)) =
      ↑(fun i => qInvSqrt (Lf i).carrier ^ k * (c.volL (Lf i) (mL i) Fin.elim0).toReal) := by
  change DiamondRing.lift (ultraInvariant P R e he) (Bounded.cls R.hc X) = _
  rw [Bounded.cls, DiamondRing.lift_ringClass]
  exact objectValue_eq P R e he ⟨⟨p, m, hm, mL, hrep⟩, c, hc, hX⟩

private theorem adjoinPt_le_base {n : ℕ} (b : Fin n → VF R.M)
    (hb : ∀ j, (b j).val ∈ R.S.base) :
    Bounded.adjoinPt (R.S.base : Set R.M) b ⊆ (R.S.base : Set R.M) := by
  refine Set.union_subset (fun _ hx => hx) ?_
  rintro _ ⟨j, rfl⟩
  exact hb j

/-- Evaluation on a fibre at a tuple of the base is computed by specializing its fibre code. -/
private theorem ultraSpR_valueAt {p n k : ℕ}
    (X : UltraObject R (n + k)) (c : VFCode p 0 (n + k)) (hc : c.IsQF)
    (m : Fin p → VF R.M) (hm : ∀ j, (m j).val ∈ R.S.base)
    (hX : c.Realizes R (vfAssign m) (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc X))
    (mL : ∀ i, Fin p → (Lf i).carrier)
    (hrep : ∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j))
    (b : Fin n → VF R.M) (hb : ∀ j, (b j).val ∈ R.S.base)
    (bL : ∀ i, Fin n → (Lf i).carrier)
    (hbrep : ∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(b j).val, hb j⟩) i = Sum.inl (bL i j)) :
    ultraSpR P R e he
        (Bounded.baseChangeKRC R.hc R.G (adjoinPt_le_base R b hb) (Bounded.valueAt R.hc R.G X b)) =
      ↑(fun i => qInvSqrt (Lf i).carrier ^ k *
        ((paramFibreCode c).volL (Lf i) (Fin.append (mL i) (bL i)) Fin.elim0).toReal) := by
  have hmem (j : Fin (p + n)) : ((Fin.append m b) j).val ∈ R.S.base := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · simpa only [Fin.append_left] using hm j
    · simpa only [Fin.append_right] using hb j
  simpa only [Bounded.valueAt, Bounded.baseChangeKRC_toKRC, Bounded.baseChange_cls] using
    ultraSpR_cls P R e he (Bounded.extObj (adjoinPt_le_base R b hb) (Bounded.fibreObject X b))
      (paramFibreCode c) (paramFibreCode_isQF c hc) (Fin.append m b) hmem
      (paramFibreCode_realizes R.hc R.ϖ R.S m b X c hX R.S.toGammaGroundContext (adjoinPt_le_base R b hb))
      (fun i => Fin.append (mL i) (bL i)) (fun j => by
        refine Fin.addCases (fun j => ?_) (fun j => ?_) j
        · simpa only [Fin.append_left] using hrep j
        · simpa only [Fin.append_right] using hbrep j)

private def signedLocal {p n r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (c : (j : Fin r) → VFCode p 0 (n + k j)) (mL : ∀ i, Fin p → (Lf i).carrier)
    (i : I) (b : Fin n → (Lf i).carrier) : ℝ :=
  ∑ j, (ε j : ℝ) * qInvSqrt (Lf i).carrier ^ (k j) *
    ((paramFibreCode (c j)).volL (Lf i) (Fin.append (mL i) b) Fin.elim0).toReal

private theorem ultraSpR_value_signed {p n r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → UltraObject R (n + k j)) (c : (j : Fin r) → VFCode p 0 (n + k j))
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) (hc : ∀ j, (c j).IsQF)
    (m : Fin p → VF R.M) (hm : ∀ j, (m j).val ∈ R.S.base)
    (hX : ∀ j, (c j).Realizes R (vfAssign m)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (X j)))
    (mL : ∀ i, Fin p → (Lf i).carrier)
    (hrep : ∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j))
    (b : Fin n → VF R.M) (hb : ∀ j, (b j).val ∈ R.S.base)
    (bL : ∀ i, Fin n → (Lf i).carrier)
    (hbrep : ∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(b j).val, hb j⟩) i = Sum.inl (bL i j)) :
    ultraSpR P R e he (Bounded.baseChangeKRC R.hc R.G (adjoinPt_le_base R b hb)
      ((signedRep k ε X).value R.hc R.G b)) = ↑(fun i => signedLocal k ε c mL i (bL i)) := by
  rw [Bounded.Rep.value, signedRep_sum k ε X hε (fun D => Bounded.valueAt R.hc R.G D.2 b)]
  simp only [map_sum, map_mul, map_intCast]
  simp_rw [ultraSpR_valueAt P R e he _ _ (hc _) m hm (hX _) mL hrep b hb bL hbrep]
  let coeG : (I → ℝ) →+* Filter.Germ (𝒰 : Filter I) ℝ := Filter.Germ.coeRingHom (𝒰 : Filter I)
  let val (j : Fin r) (i : I) : ℝ :=
    qInvSqrt (Lf i).carrier ^ (k j) *
      ((paramFibreCode (c j)).volL (Lf i) (Fin.append (mL i) (bL i)) Fin.elim0).toReal
  calc
    _ = coeG (∑ j, (ε j : I → ℝ) * val j) := by simp only [map_sum, map_mul, map_intCast]; rfl
    _ = _ := congrArg coeG (funext fun i => by
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.intCast_apply, val, signedLocal, mul_assoc])

end RealSpecialization

section Convolution

variable {K : Type} [LRV.Structure K] {ϖK : K} {Lf 𝒰}
  (P : UltraPresentation Lf 𝒰 K ϖK) (R : HenRealization) (e : K ≃[LRV] R.base)

private def evalAtBase {n : ℕ} (F : (fourierSetting R.hc R.S).Fun n) (a : Fin n → VF R.M)
    (ha : ∀ j, (a j).val ∈ R.S.base) : KRC R.hc (R.S.base : Set R.M) := by
  letI : Valued (VF R.M) (ModelValueGroup R.M) := FourierSection2.modelValued (M := R.M)
  exact Bounded.baseChangeKRC R.hc (ModelValueGroup R.M) (adjoinPt_le_base R a ha)
    (Setting.Fun.value (fourierSetting R.hc R.S) F a)

private theorem evalAtBase_convIntegrand (f g : (fourierSetting R.hc R.S).Fun 1)
    (a x : Fin 1 → VF R.M) (hx : ∀ j, (x j).val ∈ R.S.base)
    (ha_x : ∀ j, ((a - x) j).val ∈ R.S.base)
    (hax : ∀ j, ((Fin.append a x) j).val ∈ R.S.base) :
    evalAtBase R (shearFun _ (prodFun _ g f)) (Fin.append a x) hax =
      evalAtBase R f x hx * evalAtBase R g (a - x) ha_x := by
  letI : Valued (VF R.M) (ModelValueGroup R.M) := FourierSection2.modelValued (M := R.M)
  let h := adjoinPt_le_base R (Fin.append (a - x) x) (Fin.addCases
    (fun j => by simpa only [Fin.append_left] using ha_x j)
    (fun j => by simpa only [Fin.append_right] using hx j))
  have hc := (convIntegrand_value f g a x).bc_eq (adjoinPt_le_base R _ hax) h
  rw [map_mul, Bounded.baseChangeKRC_comp, Bounded.baseChangeKRC_comp] at hc
  exact hc.trans (mul_comm _ _)

private def LocalValue (spR : KRC R.hc (R.S.base : Set R.M) →+* Filter.Germ (𝒰 : Filter I) ℝ)
    {n : ℕ} (f : (fourierSetting R.hc R.S).Fun n) (loc : ∀ i, (Fin n → (Lf i).carrier) → ℝ) : Prop :=
  ∀ (b : Fin n → VF R.M) (hb : ∀ j, (b j).val ∈ R.S.base) (bL : ∀ i, Fin n → (Lf i).carrier),
    (∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(b j).val, hb j⟩) i = Sum.inl (bL i j)) →
    spR (evalAtBase R f b hb) = ↑(fun i => loc i (bL i))

private def standardRealization : HenRealization :=
  { R with
    G := ModelValueGroup R.M
    lin := inferInstance
    valued := FourierSection2.modelValued
    hv := modelValued_compatible }

private structure CodedRep {n : ℕ} (f : (fourierSetting R.hc R.S).Fun n) where
  coordinates : VFCoordinates P R e
  r : ℕ
  k : Fin r → ℕ
  sign : Fin r → ℤ
  obj : (j : Fin r) → UltraObject R (n + k j)
  code : (j : Fin r) → VFCode coordinates.p 0 (n + k j)
  signs : ∀ j, sign j = 1 ∨ sign j = -1
  qf : ∀ j, (code j).IsQF
  realizes : ∀ j, (code j).Realizes R (vfAssign coordinates.param)
    (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (obj j))
  rep : Quotient.mk _ (signedRep k sign obj) = f

private theorem codedRep_nonempty {n : ℕ} (f : (fourierSetting R.hc R.S).Fun n) :
    Nonempty (CodedRep P R e f) := by
  obtain ⟨r, k, ε, X, hε, hrep⟩ := exists_signedRep (Quotient.out f)
  obtain ⟨p, m, c, hm, hc⟩ := exists_vfCodes_realizing_vf R (fun j => n + k j)
    (fun j => Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (X j))
  have hVF (j : Fin p) : iVF (e.symm ⟨(m j).val, hm j⟩) := by
    apply (map_iVF e.toEmbedding _).mp
    change iVF (e (e.symm ⟨(m j).val, hm j⟩))
    rw [e.apply_symm_apply]
    exact (map_iVF R.S.base.subtype _).mp (m j).property
  choose mL hrepr using fun j => P.exists_vfRep Lf 𝒰 _ (hVF j)
  refine ⟨⟨⟨p, m, hm, fun i j => mL j i, hrepr⟩, r, k, ε, X, c, hε,
    fun j => (hc j).1, fun j => (hc j).2, ?_⟩⟩
  rw [hrep]
  exact Quotient.out_eq f

variable {P R e} in
private def CodedRep.loc {n : ℕ} {f : (fourierSetting R.hc R.S).Fun n} (D : CodedRep P R e f) :=
  signedLocal D.k D.sign D.code D.coordinates.localParam

private theorem codedRep_localValue (he : e ϖK = R.basePt)
    {n : ℕ} {f : (fourierSetting R.hc R.S).Fun n} (D : CodedRep P R e f) :
    LocalValue P R e (ultraSpR P (standardRealization R) e he) f D.loc := by
  intro b hb bL hbL
  let spR := ultraSpR P (standardRealization R) e he
  calc
    _ = spR (evalAtBase R (Quotient.mk _ (signedRep D.k D.sign D.obj)) b hb) :=
      congrArg (fun F => spR (evalAtBase R F b hb)) D.rep.symm
    _ = _ := ultraSpR_value_signed P (standardRealization R) e he D.k D.sign D.obj D.code D.signs D.qf
      D.coordinates.param D.coordinates.mem D.realizes D.coordinates.localParam D.coordinates.rep b hb bL hbL

private theorem LocalValue.eventually_eq {spR : KRC R.hc (R.S.base : Set R.M) →+*
      Filter.Germ (𝒰 : Filter I) ℝ} {n : ℕ} {f : (fourierSetting R.hc R.S).Fun n}
    {fL gL : ∀ i, (Fin n → (Lf i).carrier) → ℝ}
    (hf : LocalValue P R e spR f fL) (hg : LocalValue P R e spR f gL) :
    ∀ᶠ i in (𝒰 : Filter I), ∀ b, fL i b = gL i b :=
  P.eventually_forall_vf Lf 𝒰 R e (fun i b => fL i b = gL i b) (fun b hb bL hrep =>
    Filter.Germ.coe_eq.mp ((hf b hb bL hrep).symm.trans (hg b hb bL hrep)))

private theorem LocalValue.add {spR : KRC R.hc (R.S.base : Set R.M) →+*
      Filter.Germ (𝒰 : Filter I) ℝ} {n : ℕ} {f g : (fourierSetting R.hc R.S).Fun n}
    {fL gL : ∀ i, (Fin n → (Lf i).carrier) → ℝ}
    (hf : LocalValue P R e spR f fL) (hg : LocalValue P R e spR g gL) :
    LocalValue P R e spR (f + g) (fun i b => fL i b + gL i b) := by
  intro b hb bL hrep
  rw [evalAtBase, Setting.Fun.value_add, map_add, map_add]
  exact congrArg₂ (· + ·) (hf b hb bL hrep) (hg b hb bL hrep)

private theorem LocalValue.zero (spR : KRC R.hc (R.S.base : Set R.M) →+*
      Filter.Germ (𝒰 : Filter I) ℝ) {n : ℕ} :
    LocalValue P R e spR (0 : (fourierSetting R.hc R.S).Fun n) (fun _ _ => 0) := by
  intro b hb bL hrep
  rw [evalAtBase, Setting.Fun.value_zero, map_zero, map_zero]
  rfl

private theorem localValue_one (he : e ϖK = R.basePt) :
    LocalValue P R e (ultraSpR P (standardRealization R) e he)
      (1 : FnOmega (fourierSetting R.hc R.S)).1
      (fun i b => (maxIdeal (Lf i).carrier).indicator (1 : (Lf i).carrier → ℝ) (b 0)) := by
  let D : CodedRep P R e (1 : FnOmega (fourierSetting R.hc R.S)).1 :=
    { coordinates := emptyCoordinates P R e
      r := 1
      k := fun _ => 0
      sign := fun _ => 1
      obj := fun _ => Bounded.maxObj R.hc (R.S.base : Set R.M)
      code := fun _ => codeM
      signs := fun _ => Or.inl rfl
      qf := fun _ => codeM_isQF
      realizes := fun _ => by
        change codeM.Realizes R (vfAssign (Fin.elim0 : Fin 0 → VF R.M)) _
        rw [show vfAssign (Fin.elim0 : Fin 0 → VF R.M) = noParams from Subsingleton.elim _ _]
        exact codeM_realizes_maxObj R.hc R.S R.ϖ
      rep := signedRep_maxObj R.hc R.S }
  have hloc : D.loc = fun i b => (maxIdeal (Lf i).carrier).indicator (1 : (Lf i).carrier → ℝ) (b 0) := by
    funext i b
    have hb : (![b 0] : Fin 1 → (Lf i).carrier) = b :=
      funext fun j => by rw [Subsingleton.elim j 0]; rfl
    rw [← hb]
    change (∑ _j : Fin 1, ((1 : ℤ) : ℝ) * qInvSqrt (Lf i).carrier ^ 0 *
      ((paramFibreCode (m := 1) (k := 0) codeM).volL (Lf i) (Fin.append Fin.elim0 ![b 0]) Fin.elim0).toReal) = _
    simp only [Fin.sum_univ_one, Int.cast_one, pow_zero, one_mul, paramFibreCode_codeM_volL,
      Matrix.cons_val_zero]
    by_cases h : b 0 ∈ maxIdeal (Lf i).carrier <;> simp [h, Set.indicator]
  exact hloc ▸ codedRep_localValue P R e he D

private theorem eventually_convIntegrand (spR : KRC R.hc (R.S.base : Set R.M) →+*
      Filter.Germ (𝒰 : Filter I) ℝ)
    (f g : (fourierSetting R.hc R.S).Fun 1)
    (fL gL : ∀ i, (Fin 1 → (Lf i).carrier) → ℝ) (HL : ∀ i, (Fin (1 + 1) → (Lf i).carrier) → ℝ)
    (hf : LocalValue P R e spR f fL) (hg : LocalValue P R e spR g gL)
    (hH : LocalValue P R e spR (shearFun _ (prodFun _ g f)) HL) :
    ∀ᶠ i in (𝒰 : Filter I), ∀ a x : (Lf i).carrier,
      HL i (Fin.append ![a] ![x]) = fL i ![x] * gL i ![a - x] := by
  have h := P.eventually_forall_vf Lf 𝒰 R e (n := 1 + 1)
    (fun i b => HL i b = fL i ![b 1] * gL i ![b 0 - b 1]) (by
      intro b hb bL hbL
      let a : Fin 1 → VF R.M := ![b 0]
      let x : Fin 1 → VF R.M := ![b 1]
      have hab : Fin.append a x = b := by funext j; fin_cases j <;> rfl
      have ha_x : ∀ j, ((a - x) j).val ∈ R.S.base := by
        intro j
        fin_cases j
        exact (P.eventually_sub Lf 𝒰 R e (b 0) (b 1) (hb 0) (hb 1) (fun i => bL i 0)
          (fun i => bL i 1) (hbL 0) (hbL 1)).choose
      have hx : ∀ j, (x j).val ∈ R.S.base := by intro j; fin_cases j; exact hb 1
      have hax : ∀ j, ((Fin.append a x) j).val ∈ R.S.base := hab.symm ▸ hb
      have hsub := (P.eventually_sub Lf 𝒰 R e (b 0) (b 1) (hb 0) (hb 1) (fun i => bL i 0)
        (fun i => bL i 1) (hbL 0) (hbL 1)).choose_spec
      have heq := congrArg spR (evalAtBase_convIntegrand R f g a x hx ha_x hax)
      rw [map_mul] at heq
      rw [hf x hx (fun i => ![bL i 1]) (fun j => by fin_cases j; exact hbL 1),
        hg (a - x) ha_x (fun i => ![bL i 0 - bL i 1]) (fun j => by fin_cases j; exact hsub)] at heq
      have h1 : spR (evalAtBase R (shearFun _ (prodFun _ g f)) (Fin.append a x) hax) =
          ↑(fun i => HL i (bL i)) := by simpa only [hab] using hH b hb bL hbL
      rw [h1] at heq
      exact Filter.Germ.coe_eq.mp heq)
  filter_upwards [h] with i hi a x
  exact hi (Fin.append ![a] ![x])

set_option maxHeartbeats 1000000 in
private theorem eventually_starFun_value
    (spR : KRC R.hc (R.S.base : Set R.M) →+* Filter.Germ (𝒰 : Filter I) ℝ)
    (f g : (fourierSetting R.hc R.S).Fun 1)
    {r : ℕ} (k : Fin r → ℕ) (ε : Fin r → ℤ)
    (X : (j : Fin r) → DiamondCategory.VFObject (R.S.base : Set R.M) ((1 + 1) + k j))
    (hrep : Quotient.mk _ (signedRep k ε X) =
      shearFun (fourierSetting R.hc R.S) (prodFun _ g f))
    (hL pL : ∀ i, (Fin 1 → (Lf i).carrier) → ℝ)
    (hh : LocalValue P R e spR (starFun _ f g) hL)
    (hp : LocalValue P R e spR
      (Quotient.mk _ (signedRep (fun j => 1 + k j) ε
        (fun j => Bounded.permObj (finCongr (Nat.add_assoc 1 1 (k j))) (X j)))) pL)
    (hq : spR (qS (fourierSetting R.hc R.S)) =
      ↑(fun i => qInvSqrt (Lf i).carrier * ((Lf i).q : ℝ))) :
    ∀ᶠ i in (𝒰 : Filter I), ∀ a : Fin 1 → (Lf i).carrier,
      hL i a = (qInvSqrt (Lf i).carrier * ((Lf i).q : ℝ)) * pL i a := by
  apply P.eventually_forall_vf Lf 𝒰 R e
  intro a ha aL haL
  let : Valued (VF R.M) (ModelValueGroup R.M) := FourierSection2.modelValued (M := R.M)
  let S := fourierSetting R.hc R.S
  let spA : KRa S a →+* Filter.Germ (𝒰 : Filter I) ℝ :=
    spR.comp (Bounded.baseChangeKRC R.hc (ModelValueGroup R.M) (adjoinPt_le_base R a ha))
  apply starFun_value_germ S f g a spA k ε X hrep
    (fun i => qInvSqrt (Lf i).carrier * ((Lf i).q : ℝ)) (fun i => hL i (aL i)) (fun i => pL i (aL i))
  · change spR (Bounded.baseChangeKRC _ _ (adjoinPt_le_base R a ha)
      (Bounded.baseChangeKRC _ _ (Bounded.subset_adjoinPt _ _) (qS S))) = _
    rw [Bounded.baseChangeKRC_comp, FourierSection3.Bdd.baseChangeKRC_refl]
    exact hq
  · exact hh a ha aL haL
  · exact hp a ha aL haL

private theorem eventually_codedFibre_finite
    (he : e ϖK = R.basePt) (hK : ModelsTheory R.basePt HEN0)
    (hsat : Aleph1Saturated R.basePt) {p n r : ℕ}
    (k : Fin r → ℕ) (X : (j : Fin r) → DiamondCategory.VFObject (R.S.base : Set R.M) (n + k j))
    (c : (j : Fin r) → VFCode p 0 (n + k j)) (hc : ∀ j, (c j).IsQF)
    (m : Fin p → VF R.M) (hm : ∀ j, (m j).val ∈ R.S.base)
    (hX : ∀ j, (c j).Realizes R (vfAssign m)
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc (X j)))
    (mL : ∀ i, Fin p → (Lf i).carrier)
    (hrep : ∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j)) :
    ∀ᶠ i in (𝒰 : Filter I), ∀ (j : Fin r) (a : Fin n → (Lf i).carrier),
      (paramFibreCode (c j)).volL (Lf i) (Fin.append (mL i) a) Fin.elim0 < ⊤ := by
  apply Filter.eventually_all.mpr
  intro j
  exact P.eventually_of_certified Lf 𝒰 R e he _ (
    certifiedAt_paramFibre_volL_finite R hK hsat m hm (X j) (c j) (hc j) (hX j)) mL hrep

private theorem ultraSpR_q (he : e ϖK = R.basePt) :
    ultraSpR P (standardRealization R) e he (qS (fourierSetting R.hc R.S)) =
      ↑(fun i => qInvSqrt (Lf i).carrier * ((Lf i).q : ℝ)) := by
  let A := Bounded.closedDiscObject R.hc (Bounded.gammaNamed_one R.hc (R.S.base : Set R.M))
  have hparams : vfAssign (Fin.elim0 : Fin 0 → VF R.M) = (noParams : Fin 0 ⊕ Fin 0 → R.M) :=
    Subsingleton.elim _ _
  have hA : codeO.Realizes (standardRealization R) (vfAssign (Fin.elim0 : Fin 0 → VF R.M))
      (Corollary727.forgetMVF R.S.toGammaGroundContext R.hc A) := by
    have h := codeO_realizes R.hc R.S R.ϖ
    rw [hparams]
    exact ⟨rfl, h.dom, fun _ => ⟨Fin.elim0, fun j => j.elim0,
      (show (∏ j : Fin 0, Fin.elim0 j : Γ R.M) = 1 from Finset.prod_of_isEmpty _).symm⟩⟩
  have h := ultraSpR_cls P (standardRealization R) e he A codeO codeO_isQF Fin.elim0
    (fun j => j.elim0) hA (fun _ => Fin.elim0) (fun j => j.elim0)
  refine h.trans (Filter.Germ.coe_eq.mpr (Filter.Eventually.of_forall fun i => ?_))
  change qInvSqrt (Lf i).carrier ^ 1 * (codeO.volL (Lf i) Fin.elim0 Fin.elim0).toReal =
    qInvSqrt (Lf i).carrier * ((Lf i).q : ℝ)
  have hv := codeOM_volL (Lf i)
  rw [volL_prod codeO codeM codeO_isQF codeM_isQF, codeM_volL, mul_one] at hv
  rw [hv, pow_one, ENNReal.toReal_natCast]

private theorem eventually_convolution_mul (he : e ϖK = R.basePt)
    (hK : ModelsTheory R.basePt HEN0) (hsat : Aleph1Saturated R.basePt)
    (ψf : ∀ i, ↥(Psi (Lf i).carrier))
    {f g : (fourierSetting R.hc R.S).Fun 1}
    (D : CodedRep P R e f) (E : CodedRep P R e g)
    (W : CodedRep P R e (starFun (fourierSetting R.hc R.S) f g))
    (hfs : ∀ᶠ i in (𝒰 : Filter I), (Function.support fun x : (Lf i).carrier ⧸ mmSub (Lf i).carrier =>
      D.loc i ![Quotient.out x]).Finite)
    (hgs : ∀ᶠ i in (𝒰 : Filter I), (Function.support fun x : (Lf i).carrier ⧸ mmSub (Lf i).carrier =>
      E.loc i ![Quotient.out x]).Finite)
    (hhs : ∀ᶠ i in (𝒰 : Filter I), (Function.support fun x : (Lf i).carrier ⧸ mmSub (Lf i).carrier =>
      W.loc i ![Quotient.out x]).Finite)
    (hfi : ∀ᶠ i in (𝒰 : Filter I), ∀ x t, t ∈ maxIdeal (Lf i).carrier → D.loc i ![x + t] = D.loc i ![x])
    (hgi : ∀ᶠ i in (𝒰 : Filter I), ∀ x t, t ∈ maxIdeal (Lf i).carrier → E.loc i ![x + t] = E.loc i ![x]) :
    ∀ᶠ i in (𝒰 : Filter I),
      spPsi (fun x => W.loc i ![x]) (ψf i : AddChar (Lf i).carrier ℂ) =
        spPsi (fun x => D.loc i ![x]) (ψf i : AddChar (Lf i).carrier ℂ) *
          spPsi (fun x => E.loc i ![x]) (ψf i : AddChar (Lf i).carrier ℂ) := by
  let S := fourierSetting R.hc R.S
  let H := Classical.choice (codedRep_nonempty P R e (shearFun S (prodFun S g f)))
  let k' (j : Fin H.r) := 1 + H.k j
  let X' (j : Fin H.r) := Bounded.permObj (finCongr (Nat.add_assoc 1 1 (H.k j))) (H.obj j)
  let c' (j : Fin H.r) := reindexParamCode (Nat.add_assoc 1 1 (H.k j)) (H.code j)
  let J : CodedRep P R e (Quotient.mk _ (signedRep k' H.sign X')) :=
    { coordinates := H.coordinates
      r := H.r
      k := k'
      sign := H.sign
      obj := X'
      code := c'
      signs := H.signs
      qf := fun j => reindexParamCode_isQF _ _ (H.qf j)
      realizes := fun j => reindexParamCode_realizes_pint (H.obj j) (H.code j) _ (H.realizes j)
      rep := rfl }
  have hprod := eventually_convIntegrand P R e _ f g D.loc E.loc H.loc
    (codedRep_localValue P R e he D) (codedRep_localValue P R e he E) (codedRep_localValue P R e he H)
  have hvalue := eventually_starFun_value P R e _ f g H.k H.sign H.obj H.rep W.loc J.loc
    (codedRep_localValue P R e he W) (codedRep_localValue P R e he J) (ultraSpR_q P R e he)
  have hfin := eventually_codedFibre_finite P R e he hK hsat H.k H.obj H.code H.qf
    H.coordinates.param H.coordinates.mem H.realizes H.coordinates.localParam H.coordinates.rep
  have hfin' := eventually_codedFibre_finite P R e he hK hsat k' X' c' J.qf
    J.coordinates.param J.coordinates.mem J.realizes J.coordinates.localParam J.coordinates.rep
  filter_upwards [hfs, hgs, hhs, hfi, hgi, hprod, hvalue, hfin, hfin'] with i fs gs hs fi gi hP hV hF hF'
  refine spPsi_eq_mul_of_signedPint (Lf i) H.k H.sign H.code H.qf (H.coordinates.localParam i)
    fs gs hs fi gi (fun j a x => hF j (Fin.append ![a] x)) (fun j a => hF' j ![a]) ?_ ?_ (ψf i).property.1
  · intro a x
    change H.loc i (Fin.append ![a] x) = D.loc i ![x 0] * E.loc i ![a - x 0]
    have hx : (![x 0] : Fin 1 → (Lf i).carrier) = x := by
      funext j
      fin_cases j
      rfl
    simpa only [hx] using hP a (x 0)
  · intro a
    exact hV ![a]

/-- Invariance under translation by the valuation ring or the maximal ideal transfers
uniformly to the local specializations. -/
private theorem eventually_invariant (he : e ϖK = R.basePt)
    (spR : KRC R.hc (R.S.base : Set R.M) →+* Filter.Germ (𝒰 : Filter I) ℝ)
    (closed : Bool) (f : (fourierSetting R.hc R.S).Fun 1)
    (fL : ∀ i, (Fin 1 → (Lf i).carrier) → ℝ)
    (hf : LocalValue P R e spR f fL)
    (hinv : Inv (fourierSetting R.hc R.S) (ambientNeighborhood closed R.M) f) :
    ∀ᶠ i in (𝒰 : Filter I), ∀ d t : (Lf i).carrier,
      t ∈ localNeighborhood closed (Lf i) → fL i ![d + t] = fL i ![d] := by
  have h := P.eventually_forall_vf Lf 𝒰 R e (n := 2)
    (fun i b => b 0 - b 1 ∈ localNeighborhood closed (Lf i) → fL i ![b 0] = fL i ![b 1]) (by
      intro b hb bL hbL
      obtain ⟨hmem, hrep⟩ := P.eventually_sub Lf 𝒰 R e (b 0) (b 1) (hb 0) (hb 1)
        (fun i => bL i 0) (fun i => bL i 1) (hbL 0) (hbL 1)
      let u : R.base := ⟨(b 0 - b 1).val, hmem⟩
      have hmem_iff : b 0 - b 1 ∈ ambientNeighborhood closed R.M ↔
          ∀ᶠ i in (𝒰 : Filter I), bL i 0 - bL i 1 ∈ localNeighborhood closed (Lf i) := by
        refine (neighborhoodFormula_base closed R (b 0 - b 1) hmem).symm.trans ?_
        have hpoint := holds_equiv (ϖ := ϖK) e (neighborhoodFormula closed) (fun _ => e.symm u)
        rw [he, show e ∘ (fun _ : Unit => e.symm u) = fun _ => u from
          funext fun _ => e.apply_symm_apply u] at hpoint
        apply hpoint.trans
        apply (P.los (neighborhoodFormula closed) (fun _ => e.symm u)).trans
        apply Filter.eventually_congr
        filter_upwards [hrep] with i hi
        have hfun : (fun _ : Unit => P.rep (e.symm u) i) = fun _ => Sum.inl (bL i 0 - bL i 1) :=
          funext fun _ => hi
        rw [hfun]
        exact neighborhoodFormula_local closed (Lf i) (bL i 0 - bL i 1)
      by_cases hloc : b 0 - b 1 ∈ ambientNeighborhood closed R.M
      · have hb₀ (j : Fin 1) : (![b 0] j).val ∈ R.S.base := by fin_cases j; exact hb 0
        have hb₁ (j : Fin 1) : (![b 1] j).val ∈ R.S.base := by fin_cases j; exact hb 1
        have hEq : evalAtBase R f ![b 0] hb₀ = evalAtBase R f ![b 1] hb₁ := by
          letI := FourierSection2.modelValued (M := R.M)
          exact (hinv ![b 0] ![b 1] hloc).bc_eq (adjoinPt_le_base R _ hb₀) (adjoinPt_le_base R _ hb₁)
        have hs := congrArg spR hEq
        rw [hf _ hb₀ (fun i => ![bL i 0]) (fun j => by fin_cases j; exact hbL 0),
          hf _ hb₁ (fun i => ![bL i 1]) (fun j => by fin_cases j; exact hbL 1)] at hs
        exact (Filter.Germ.coe_eq.mp hs).mono fun i hi _ => hi
      · exact ((Ultrafilter.eventually_not).mpr (mt hmem_iff.mpr hloc)).mono fun i hi hbad =>
          (hi hbad).elim)
  filter_upwards [h] with i hi d t ht
  exact hi ![d + t, d] (by simpa using ht)

private theorem CodedRep.eventually_finite (he : e ϖK = R.basePt)
    {f : (fourierSetting R.hc R.S).Fun 1} (D : CodedRep P R e f) :
    ∀ᶠ i in (𝒰 : Filter I), (Function.support
      fun x : (Lf i).carrier ⧸ mmSub (Lf i).carrier => D.loc i ![Quotient.out x]).Finite := by
  have hs (j : Fin D.r) := P.eventually_of_certified Lf 𝒰 R e he
    (vfBaseAssign R.S.base D.coordinates.param D.coordinates.mem)
    (certifiedAt_fibreSupport R D.coordinates.param D.coordinates.mem
      (D.obj j) (D.code j) (D.qf j) (D.realizes j))
    D.coordinates.localParam D.coordinates.rep
  filter_upwards [Filter.eventually_all.mpr hs] with i hi
  refine (Set.finite_iUnion hi).subset ?_
  intro x hx
  by_contra h
  have hz (j : Fin D.r) : ((paramFibreCode (D.code j)).volL (Lf i)
      (Fin.append (D.coordinates.localParam i) ![Quotient.out x]) Fin.elim0).toReal = 0 :=
    not_not.mp fun hj => h (Set.mem_iUnion.mpr ⟨j, hj⟩)
  exact hx (by simp only [CodedRep.loc, signedLocal, hz, mul_zero, Finset.sum_const_zero])

end Convolution

/-- **Proposition 3.8.** Let `L*` be presented by `P`, placed as the henselian base `𝕄 = S'.base ∋ ϖ'` of a
saturated, strongly homogeneous model `M'` of `ACVF ∪ {ϖ ∈ 𝔪 \ 0}` (the data of a henselian realization,
Lemma I.4.1; `e : L* ≅ 𝕄`), and let `S_R` be the base `𝕊_ϖ = dcl(ϖ')` in `M'` (henselian). There are ring homomorphisms
`sp* : KRC_{L*} → ∏_𝒰 ℝ` and `sp* : KCC_{L*} → ∏_𝒰 ℂ` such that
(a) `sp*([𝐗] √u^{-k}) = (q_L^{-k/2} vol_L(𝐗_{m_L}))_𝒰` for an object `𝐗` defined by a quantifier-free code at a
tuple `m*` of `VF(L*)`, with representatives `m_L`;
(b) `sp*([Φ]) = (sp_{ψ_L}(Φ_{m_L}))_𝒰` for `Φ ∈ fn^b(Ω)` over `L*` with a representative given by codes at `m*`;
(c) the composition with the base change `KRC_{𝕊_ϖ} → KRC_{L*}` (resp. `KCC`) is the image of `sp` in the
ultraproduct. -/
theorem proposition_3_8 (h𝒰 : ∀ N : ℕ, {i | N < (Lf i).p} ∈ 𝒰)
    (ψf : ∀ i, ↥(Psi (Lf i).carrier))
    {K : Type} [LRV.Structure K] {ϖK : K} (P : UltraPresentation Lf 𝒰 K ϖK)
    {M' : Type} [LRV.Structure M'] [M' ⊨ Axioms.ACVF] (hc' : CanonicalStructure.IsCanonical (M := M'))
    [CharZero (VF M')] (ϖ' : M') (hU' : ModelsTheory ϖ' ACVFpt) (S' : PaperBase M')
    (hens' : SpecializingHK.PaperI.Section3.IsHenselian S'.base) (hϖ' : ϖ' ∈ S'.base)
    (e : K ≃[LRV] S'.base) (he : e ϖK = ⟨ϖ', hϖ'⟩)
    (SR : PaperBase M') (hSR : SR.base = pointedBase hc' ϖ')
    (hhensR : SpecializingHK.PaperI.Section3.IsHenselian SR.base) (hSRle : SR.base ≤ S'.base) :
    ∃ (spR : KRC hc' (S'.base : Set M') →+* Filter.Germ (𝒰 : Filter I) ℝ)
      (spC : KCC (fourierSetting hc' S') →+* Filter.Germ (𝒰 : Filter I) ℂ),
      -- (a) the value on classes of objects defined at a tuple of `VF(L*)`
      (∀ {p k : ℕ} (X : DiamondCategory.VFObject (S'.base : Set M') k) (c : VFCode p 0 k), c.IsQF →
        ∀ (m : Fin p → VF M') (hm : ∀ j, (m j).val ∈ (S'.base : Set M')),
          c.RealizesIn hc' S'.toGammaGroundContext.base ϖ' (vfAssign m)
            (Corollary727.forgetMVF S'.toGammaGroundContext hc' X) →
          ∀ mL : ∀ i, Fin p → (Lf i).carrier,
            (∀ j, ∀ᶠ i in (𝒰 : Filter I),
              P.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j)) →
            spR (Bounded.toKRC hc' (ModelValueGroup M') _ (Bounded.cls hc' X)) =
              ↑(fun i => qInvSqrt (Lf i).carrier ^ k * (c.volL (Lf i) (mL i) Fin.elim0).toReal)) ∧
      -- (b) the value on `KCC`
      (∀ {p r : ℕ} (Φ : FnOmega (fourierSetting hc' S')) (k : Fin r → ℕ) (ε : Fin r → ℤ)
        (X : (j : Fin r) → DiamondCategory.VFObject (S'.base : Set M') (1 + k j))
        (c : (j : Fin r) → VFCode p 0 (1 + k j)), (∀ j, ε j = 1 ∨ ε j = -1) → (∀ j, (c j).IsQF) →
        Quotient.mk _ (signedRep k ε X) = Φ.1 →
        ∀ (m : Fin p → VF M') (hm : ∀ j, (m j).val ∈ (S'.base : Set M')),
          (∀ j, (c j).RealizesIn hc' S'.toGammaGroundContext.base ϖ' (vfAssign m)
            (Corollary727.forgetMVF S'.toGammaGroundContext hc' (X j))) →
        ∀ mL : ∀ i, Fin p → (Lf i).carrier,
          (∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j)) →
          spC (Ideal.Quotient.mk _ Φ) =
            ↑(fun i => spPsi (fun d : (Lf i).carrier => ∑ j, (ε j : ℝ) * qInvSqrt (Lf i).carrier ^ (k j) *
              ((paramFibreCode (c j)).volL (Lf i) (Fin.append (mL i) ![d]) Fin.elim0).toReal)
              (ψf i : AddChar (Lf i).carrier ℂ))) ∧
      -- (c) compatibility with `sp` over `𝕊_ϖ`
      (∀ x : KRC hc' (SR.base : Set M'),
        spR (Bounded.baseChangeKRC hc' (ModelValueGroup M') hSRle x) =
          toUltra Lf 𝒰 h𝒰 (sp hc' ϖ' hU' SR hSR hhensR x)) ∧
      (∀ (Φ : FnOmega (fourierSetting hc' SR)) (R0 : Bounded.Rep (M := M') (SR.base : Set M') 1),
        Quotient.mk _ R0 = Φ.1 →
        spC (FourierSection4.Bdd.kccBc hSRle (Ideal.Quotient.mk _ Φ)) =
          ↑(fun i => spPsi (loc1 hc' ϖ' hU' SR hSR R0 (Lf i))
            (ψf i : AddChar (Lf i).carrier ℂ))) := by
  let R : HenRealization :=
    { M := M'
      hc := hc'
      S := S'
      hens := hens'
      ϖ := ϖ'
      mem := hϖ'
      point := ((modelsTheory_ACVFpt_iff ϖ').mp hU').2.2
      charZero := inferInstance
      G := ModelValueGroup M'
      hv := modelValued_compatible }
  let spR : KRC hc' (S'.base : Set M') →+* Filter.Germ (𝒰 : Filter I) ℝ := ultraSpR P R e he
  have hComplex : ∃ spC : KCC (fourierSetting hc' S') →+* Filter.Germ (𝒰 : Filter I) ℂ,
      ∀ {p r : ℕ} (Φ : FnOmega (fourierSetting hc' S')) (k : Fin r → ℕ) (ε : Fin r → ℤ)
        (X : (j : Fin r) → DiamondCategory.VFObject (S'.base : Set M') (1 + k j))
        (c : (j : Fin r) → VFCode p 0 (1 + k j)), (∀ j, ε j = 1 ∨ ε j = -1) → (∀ j, (c j).IsQF) →
        Quotient.mk _ (signedRep k ε X) = Φ.1 →
        ∀ (m : Fin p → VF M') (hm : ∀ j, (m j).val ∈ (S'.base : Set M')),
          (∀ j, (c j).RealizesIn hc' S'.toGammaGroundContext.base ϖ' (vfAssign m)
            (Corollary727.forgetMVF S'.toGammaGroundContext hc' (X j))) →
        ∀ mL : ∀ i, Fin p → (Lf i).carrier,
          (∀ j, ∀ᶠ i in (𝒰 : Filter I), P.rep (e.symm ⟨(m j).val, hm j⟩) i = Sum.inl (mL i j)) →
          spC (Ideal.Quotient.mk _ Φ) =
            ↑(fun i => spPsi (fun d : (Lf i).carrier => ∑ j, (ε j : ℝ) * qInvSqrt (Lf i).carrier ^ (k j) *
              ((paramFibreCode (c j)).volL (Lf i) (Fin.append (mL i) ![d]) Fin.elim0).toReal)
              (ψf i : AddChar (Lf i).carrier ℂ)) := by
    have hK : ModelsTheory R.basePt HEN0 := by
      refine ⟨fun σ hσ => ?_⟩
      have h := (holds_equiv (ϖ := ϖK) e σ default).mpr
        ((P.models_HEN0 Lf 𝒰 h𝒰).realize_of_mem σ hσ)
      rw [he, Subsingleton.elim (e ∘ default) default] at h
      exact h
    have hsat : Aleph1Saturated R.basePt := by
      rw [← (show e ϖK = R.basePt from he)]
      exact aleph1Saturated_equiv e (P.aleph1Saturated Lf 𝒰 h𝒰)
    let S := fourierSetting hc' S'
    let a (Φ : FnOmega S) := Classical.choice (codedRep_nonempty P R e Φ.1)
    let f (Φ : FnOmega S) (i : I) := spPsi (fun d => (a Φ).loc i ![d]) (ψf i : AddChar (Lf i).carrier ℂ)
    have hval (Φ : FnOmega S) := codedRep_localValue P R e he (a Φ)
    have hfinite (Φ : FnOmega S) := CodedRep.eventually_finite P R e he (a Φ)
    have hinv (Φ : FnOmega S) := eventually_invariant P R e he spR false Φ.1 (a Φ).loc (hval Φ) Φ.2
    have hzero : ∀ᶠ i in (𝒰 : Filter I), f 0 i = 0 := by
      filter_upwards [LocalValue.eventually_eq P R e (hval 0) (LocalValue.zero P R e spR (n := 1))] with i hi
      change spPsi (fun d => (a 0).loc i ![d]) _ = 0
      rw [show (fun d => (a 0).loc i ![d]) = 0 from funext fun d => hi ![d] ]
      simp [spPsi]
    have hone : ∀ᶠ i in (𝒰 : Filter I), f 1 i = 1 := by
      filter_upwards [LocalValue.eventually_eq P R e (hval 1) (localValue_one P R e he)] with i hi
      change spPsi (fun d => (a 1).loc i ![d]) _ = 1
      rw [show (fun d => (a 1).loc i ![d]) = (maxIdeal (Lf i).carrier).indicator 1 from
        funext fun d => hi ![d] ]
      exact spPsi_indicator_maxIdeal (ψf i).property.1
    have hadd (Φ Ψ : FnOmega S) : ∀ᶠ i in (𝒰 : Filter I), f (Φ + Ψ) i = f Φ i + f Ψ i := by
      have h := LocalValue.add P R e (hval Φ) (hval Ψ)
      filter_upwards [LocalValue.eventually_eq P R e (hval (Φ + Ψ)) h, hfinite Φ, hfinite Ψ] with i hi hΦ hΨ
      change spPsi (fun d => (a (Φ + Ψ)).loc i ![d]) _ =
        spPsi (fun d => (a Φ).loc i ![d]) _ + spPsi (fun d => (a Ψ).loc i ![d]) _
      rw [show (fun d => (a (Φ + Ψ)).loc i ![d]) = (fun d => (a Φ).loc i ![d] + (a Ψ).loc i ![d]) from
        funext fun d => hi ![d] ]
      exact spPsi_add_of_finite hΦ hΨ (ψf i).property.1
    have hmul (Φ Ψ : FnOmega S) : ∀ᶠ i in (𝒰 : Filter I), f (Φ * Ψ) i = f Φ i * f Ψ i :=
      eventually_convolution_mul P R e he hK hsat ψf (a Φ) (a Ψ) (a (Φ * Ψ))
        (hfinite Φ) (hfinite Ψ) (hfinite (Φ * Ψ)) (hinv Φ) (hinv Ψ)
    have hideal (Φ : FnOmega S) (hΦ : Φ ∈ fnVOIdeal S) : ∀ᶠ i in (𝒰 : Filter I), f Φ i = 0 := by
      have h := eventually_invariant P R e he spR true Φ.1 (a Φ).loc (hval Φ) ((mem_fnVOIdeal Φ).mp hΦ)
      filter_upwards [h, hfinite Φ] with i hi hs
      exact spPsi_eq_zero_of_invariant hs hi (ψf i).property
    obtain ⟨spC, hspC⟩ := exists_ultraKCC_of_local S (𝒰 : Filter I) f hzero hone hadd hmul hideal
    refine ⟨spC, ?_⟩
    intro p r Φ k ε X c hε hc hX m hm hreal mL hrep
    let D : CodedRep P R e Φ.1 := ⟨⟨p, m, hm, mL, hrep⟩, r, k, ε, X, c, hε, hc, hreal, hX⟩
    refine (hspC Φ).trans (Filter.Germ.coe_eq.mpr ?_)
    filter_upwards [LocalValue.eventually_eq P R e (hval Φ) (codedRep_localValue P R e he D)] with i hi
    change spPsi (fun d => (a Φ).loc i ![d]) _ = spPsi (fun d => D.loc i ![d]) _
    rw [show (fun d => (a Φ).loc i ![d]) = (fun d => D.loc i ![d]) from funext fun d => hi ![d] ]
  obtain ⟨spC, hB⟩ := hComplex
  refine ⟨spR, spC, ultraSpR_cls P R e he, hB, ?_, ?_⟩
  · intro x
    apply ultra_sp_baseChange_real (hc := hc') (T := S')
      (show (SR.base : Set M') ⊆ S'.base from hSRle) hU' hSR hhensR Lf
      (tendsto_ultra Lf 𝒰 h𝒰) spR ?_ x
    intro k X c hcq hcX
    have hparams : vfAssign (Fin.elim0 : Fin 0 → VF M') = (noParams : Fin 0 ⊕ Fin 0 → M') :=
      Subsingleton.elim _ _
    exact ultraSpR_cls P R e he X c hcq Fin.elim0 (fun j => j.elim0)
      (by simpa only [hparams] using hcX) (fun _ => Fin.elim0) (fun j => j.elim0)
  · intro Φ R0 hR0
    apply ultra_sp_baseChange_complex (hc := hc') (T := S')
      (show (SR.base : Set M') ⊆ S'.base from hSRle) hU' hSR Lf ψf spC ?_ Φ R0 hR0
    intro r Ψ k ε X c hε hcq hX hcX
    have hparams : vfAssign (Fin.elim0 : Fin 0 → VF M') = (noParams : Fin 0 ⊕ Fin 0 → M') :=
      Subsingleton.elim _ _
    exact hB Ψ k ε X c hε hcq hX Fin.elim0 (fun j => j.elim0)
      (by simpa only [hparams] using hcX) (fun _ => Fin.elim0) (fun j => j.elim0)

end SpecializingHK.PaperIII.Section3
