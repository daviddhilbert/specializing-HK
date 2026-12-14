import SpecializingHK.PaperII.Section5.ExpData

/-!
# Paper II, Example 5.3: explicit restricted and translation morphisms

Example 5.3 of `paper/uniform-integration.tex`:
* (1) "`F` restricts to an isomorphism between `𝐄[c]` and `𝐄'[c]` for every `c`, so `𝐄 - 𝐄'` is
  negligible."
* (2) "For `c ∈ VF` and `t ∈ 𝒪` the translation `z ↦ z + t` induces an isomorphism between
  `𝐄⁺[c]` and `𝐄⁺[c + t]`. So `𝐄⁺` is negligible."

This module strengthens `Exam53_1` and `Exam53_2` to `Exam53_1Restrict` and `Exam53_2Translate`
by exposing the explicit morphisms `φ : GammaGroundMeasuredVFHom … W.1 W'.1` constructed in
`ExpData.lean` together with their underlying pointwise-preserving essential bijections (and,
for (2), the global translation bijection on the whole domain of `W`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

open Classical FirstOrder FirstOrder.Language
open SpecialTransformations.Milestone0 SpecialTransformations.Milestone0.LRV
open SpecialTransformations.Milestone0.Transfer
open SpecialTransformations.DefinableGeometry
open SpecialTransformations.Section3 SpecialTransformations.Section4 SpecialTransformations.Section9
open IntegrationInACVF.Section7
open DiamondIntegral.Section3
open DiamondIntegral.Section2 (VF vfValue)

namespace SpecializingHK.PaperII.Section5

open SpecializingHK.PaperI
open SpecializingHK.PaperI.Section2 SpecializingHK.PaperI.Section5

set_option allowUnsafeReducibility true in
attribute [local reducible] SpecialTransformations.DefinableGeometry.Space.prod
  SpecialTransformations.DefinableGeometry.Space.ofEmbedding
  SpecialTransformations.Section4.rawMixedSpace
  SpecialTransformations.Section4.rawVFSpace SpecialTransformations.Section4.rawRVSpace

section Statements

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- `g : GammaGroundEssentialVFMap U.domain V.domain` is a pointwise-preserving underlying
essential bijection representing the measured `VF`-morphism `φ : U → V`:
* in degree `0`, `g` preserves weights pointwise, has `g.source = U.domain` and
  `g.target = V.domain`, and agrees everywhere with `φ.bijection`;
* in degree `k + 1`, `g` preserves weights pointwise and induces the generic equivalence `φ.val`. -/
def RepresentsHom {hc : CanonicalStructure.IsCanonical (M := M)}
    (T : PaperBase M) :
    ∀ {k : ℕ} {U V : Obj hc T k},
      GammaGroundEssentialVFMap U.domain V.domain →
      GammaGroundMeasuredVFHom T.toGammaGroundContext.uncountable.le
        T.toGammaGroundContext.saturated T.toGammaGroundContext.small_real hv U V → Prop
  | 0, U, V, g, φ =>
      g.Preserves Values.vfValueHom (gammaGroundMeasuredVFWeight U) (gammaGroundMeasuredVFWeight V) ∧
      g.source = U.domain ∧ g.target = V.domain ∧
      ∀ p : g.source, (g.map p).val = (φ.bijection.map ⟨p.val, g.source_subset p.property⟩).val
  | k + 1, U, V, g, φ =>
      g.Preserves Values.vfValueHom (gammaGroundMeasuredVFWeight U) (gammaGroundMeasuredVFWeight V) ∧
      g.genericEquiv T.toGammaGroundContext.uncountable.le T.toGammaGroundContext.saturated
        T.toGammaGroundContext.small_real hv (Nat.zero_lt_succ k) = φ.val

omit [CharZero (VF M)] [LinearOrderedCommGroupWithZero G] [Valued (VF M) G] in
/-- `q` is obtained from `p` by translating the last `VF` coordinate by `t` while keeping the
first `k` `VF` coordinates and all `RV` coordinates unchanged (across `h : r₁ = r₂`). -/
def IsLastShift {k r₁ r₂ : ℕ} (h : r₁ = r₂) (t : VF M)
    (p : (rawMixedSpace (M := M) (k + 1) r₁).Carrier)
    (q : (rawMixedSpace (M := M) (k + 1) r₂).Carrier) : Prop :=
  (∀ i : Fin k, q.1 (Fin.castAdd 1 i) = p.1 (Fin.castAdd 1 i)) ∧
  q.1 (Fin.last k) = p.1 (Fin.last k) + t ∧
  ∀ j : Fin r₂, q.2 j = p.2 (Fin.cast h.symm j)

/-- **Example 5.3 (1)** (explicit restriction of `F`):
"`F` restricts to an isomorphism between `𝐄[c]` and `𝐄'[c]` for every `c`, so `𝐄 - 𝐄'` is
negligible."

Let:
* `S : PaperBase M` and `k : ℕ`;
* `E E' : ExpDatum hc S k` be exponential data over `S`;
* `F : GammaGroundEssentialVFMap E.obj.1.domain E'.obj.1.domain` preserve the measured weight
  pointwise;
* `Z` be a definable set over `S` of `VF`-dimension `< k` outside which
  `ξ'(F(x)) - ξ(x) ∈ 𝔪`.

Then:
* for every `c : VF M` and all shifts `W` of `E` and `W'` of `E'` at `c` over
  `T = ext hc S ![c]`, there exist a morphism
  ```
  φ : GammaGroundMeasuredVFHom … W.1 W'.1
  ```
  over `T`, an essential bijection `g : GammaGroundEssentialVFMap W.1.domain W'.1.domain`
  representing `φ` (`RepresentsHom hv T g φ`), and arity equalities `h₁ : W.1.arity = E.obj.1.arity`
  and `h₂ : W'.1.arity = E'.obj.1.arity`, such that every point `x` of `g.source` lies in
  `F.source` (casting `RV` coordinates by `h₁`) and `g.map x` equals `F.map x` (casting `RV`
  coordinates by `h₂`);
* `Negligible hc hv S ![E, E'] ![1, -1]`. -/
def Exam53_1Restrict : Prop :=
  ∀ (S : PaperBase M) {k : ℕ} (E E' : ExpDatum hc S k)
    (F : GammaGroundEssentialVFMap E.obj.1.domain E'.obj.1.domain),
    F.Preserves Values.vfValueHom (gammaGroundMeasuredVFWeight E.obj.1)
      (gammaGroundMeasuredVFWeight E'.obj.1) →
    (∃ Z : GammaGroundDefSet hc S.toGammaGroundContext.base
        (rawMixedSpace (M := M) k E.obj.1.arity),
      DiamondIntegral.Section2.vfDimension Z.carrier < (k : WithBot ℕ) ∧
      ∀ x : F.source, x.val ∉ Z.carrier →
        InMax (E'.ξ ⟨(F.map x).val, F.target_subset (F.map x).property⟩ -
          E.ξ ⟨x.val, F.source_subset x.property⟩)) →
    (∀ (c : VF M),
      let T := ext hc S ![c]
      let ctx := T.toGammaGroundContext
      ∀ (W W' : BddObj hc T k),
        IsShift (le_ext hc S ![c]) E c W.1 →
        IsShift (le_ext hc S ![c]) E' c W'.1 →
        ∃ (φ : GammaGroundMeasuredVFHom ctx.uncountable.le ctx.saturated ctx.small_real hv
            W.1 W'.1)
          (g : GammaGroundEssentialVFMap W.1.domain W'.1.domain)
          (h₁ : W.1.arity = E.obj.1.arity)
          (h₂ : W'.1.arity = E'.obj.1.arity),
          RepresentsHom hv T g φ ∧
          ∀ x : g.source,
            ∃ hx : (x.val.1, fun j => x.val.2 (Fin.cast h₁.symm j)) ∈ F.source.carrier,
              (g.map x).val =
                ((F.map ⟨_, hx⟩).val.1, fun j => (F.map ⟨_, hx⟩).val.2 (Fin.cast h₂ j))) ∧
    Negligible hc hv S ![E, E'] ![1, -1]

/-- **Example 5.3 (2)** (explicit translation isomorphism and cancellation rule):
"For `c ∈ VF` and `t ∈ 𝒪` the translation `z ↦ z + t` induces an isomorphism between `𝐄⁺[c]` and
`𝐄⁺[c + t]`. So `𝐄⁺` is negligible."

Let:
* `S : PaperBase M`, `k : ℕ`, and `E : ExpDatum hc S k`.

Then:
* there exists `E' : ExpDatum hc S (k + 1)` with `IsPlus hc S E E'`;
* for every `E'` with `IsPlus hc S E E'`:
  * for every `c t : VF M` with `InO t` and all shifts `W` of `E'` at `c` and `W'` of `E'` at
    `c + t` over `T = ext hc S ![c, t]`, there exist a morphism
    ```
    φ : GammaGroundMeasuredVFHom … W.1 W'.1
    ```
    over `T`, a pointwise-preserving representative
    `g : GammaGroundEssentialVFMap W.1.domain W'.1.domain` of `φ` (`RepresentsHom hv T g φ`,
    whose source has complement of `VF`-dimension `< k + 1`), a global bijection
    `τ : GammaGroundBijection W.1.domain W'.1.domain` on the whole domain of `W` whose essential
    lift induces `φ.val`, and `h : W.1.arity = W'.1.arity`, such that both `g` (on `g.source`)
    and `τ` (on `W.1.domain`) map `(x, z)` to `(x, z + t)` with the `RV` coordinates unchanged
    (`IsLastShift h t`);
  * `Negligible hc hv S ![E'] ![1]`. -/
def Exam53_2Translate : Prop :=
  ∀ (S : PaperBase M) {k : ℕ} (E : ExpDatum hc S k),
    (∃ E' : ExpDatum hc S (k + 1), IsPlus hc S E E') ∧
    ∀ E' : ExpDatum hc S (k + 1), IsPlus hc S E E' →
      (∀ (c t : VF M), InO t →
        let T := ext hc S ![c, t]
        let ctx := T.toGammaGroundContext
        ∀ (W W' : BddObj hc T (k + 1)),
          IsShift (le_ext hc S ![c, t]) E' c W.1 →
          IsShift (le_ext hc S ![c, t]) E' (c + t) W'.1 →
          ∃ (φ : GammaGroundMeasuredVFHom ctx.uncountable.le ctx.saturated ctx.small_real hv
              W.1 W'.1)
            (g : GammaGroundEssentialVFMap W.1.domain W'.1.domain)
            (τ : GammaGroundBijection W.1.domain W'.1.domain)
            (h : W.1.arity = W'.1.arity),
            RepresentsHom hv T g φ ∧
            (gammaEssentialOfBijection τ).genericEquiv ctx.uncountable.le ctx.saturated
              ctx.small_real hv (Nat.zero_lt_succ k) = φ.val ∧
            (∀ p : g.source, IsLastShift h t p.val (g.map p).val) ∧
            (∀ p : W.1.domain, IsLastShift h t p.val (τ.map p).val)) ∧
      Negligible hc hv S ![E'] ![1]

theorem exam53_1_of_restrict (h : Exam53_1Restrict hc hv) : Exam53_1 hc hv := by
  intro S k E E' F hF hZ
  obtain ⟨hmap, hneg⟩ := h S E E' F hF hZ
  refine ⟨fun c W W' hW hW' => ?_, hneg⟩
  obtain ⟨φ, _⟩ := hmap c W W' hW hW'
  exact ⟨φ⟩

theorem exam53_2_of_translate (h : Exam53_2Translate hc hv) : Exam53_2 hc hv := by
  intro S k E
  obtain ⟨hex, hplus⟩ := h S E
  exact ⟨hex, fun E' hE' => (hplus E' hE').2⟩

end Statements

section Helpers

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]

private theorem vfValue_le_iff (x y : VF M) :
    vfValue y ≤ vfValue x ↔
      Values.presentationValuation (M := M) x ≤ Values.presentationValuation (M := M) y :=
  (Values.vf_pred_iff_gamma_le x y).symm.trans (Values.presentation_compatible x y)

private theorem vfValue_add_ge_min (x y : VF M) :
    min (vfValue x) (vfValue y) ≤ vfValue (x + y) := by
  have hle := (Values.presentationValuation (M := M)).map_add x y
  rcases le_total (Values.presentationValuation (M := M) x)
      (Values.presentationValuation (M := M) y) with h | h
  · rw [max_eq_right h] at hle
    exact (min_le_right _ _).trans ((vfValue_le_iff _ _).mpr hle)
  · rw [max_eq_left h] at hle
    exact (min_le_left _ _).trans ((vfValue_le_iff _ _).mpr hle)

private theorem vfValue_neg (x : VF M) : vfValue (-x) = vfValue x := by
  apply le_antisymm
  · exact (vfValue_le_iff x (-x)).mpr (by rw [Valuation.map_neg])
  · exact (vfValue_le_iff (-x) x).mpr (by rw [Valuation.map_neg])

private theorem inO_add {x y : VF M} (hx : InO x) (hy : InO y) : InO (x + y) :=
  (le_min hx hy).trans (vfValue_add_ge_min x y)

private theorem inO_neg {x : VF M} (hx : InO x) : InO (-x) := by
  unfold InO at hx ⊢
  rwa [vfValue_neg]

private theorem inMax_add {x y : VF M} (hx : InMax x) (hy : InMax y) : InMax (x + y) :=
  (lt_min hx hy).trans_le (vfValue_add_ge_min x y)

private theorem inMax_neg {x : VF M} (hx : InMax x) : InMax (-x) := by
  unfold InMax at hx ⊢
  rwa [vfValue_neg]

private theorem inMax_add_iff_right {x y : VF M} (hx : InMax x) :
    InMax (x + y) ↔ InMax y := by
  constructor
  · intro hxy
    have : y = (-x) + (x + y) := by ring
    rw [this]
    exact inMax_add (inMax_neg hx) hxy
  · exact inMax_add hx

private theorem baseChange_gamma {S T : PaperBase M} (hST : S.base ≤ T.base) :
    S.toGammaGroundContext.base.gamma ⊆ T.toGammaGroundContext.base.gamma := by
  rintro γ ⟨t, ht, rfl⟩
  exact ⟨t, hST ht, rfl⟩

private theorem vf_neg_mem_base (T : PaperBase M) {x : VF M}
    (hx : x.val ∈ (T.base : Set M)) : (-x).val ∈ (T.base : Set M) :=
  T.base.fun_mem Fn.vfNeg ![x.val] (fun i => by fin_cases i; exact hx)

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_const_mem {α : Type} {P : Set M} {a : M} (ha : a ∈ P) :
    P.DefinableFun LRV (fun _ : α → M => a) :=
  LRV.definableFun_const α ha

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_funSym {α : Type} {P : Set M} {k : ℕ} (fn : LRV.Functions k)
    (args : Fin k → (α → M) → M) (hargs : ∀ i, P.DefinableFun LRV (args i)) :
    P.DefinableFun LRV (fun z => Structure.funMap (L := LRV) fn (fun i => args i z)) :=
  (Set.DefinableFun.of_empty (Set.DefinableFun.fun_symbol (M := M) (L := LRV) fn)).comp
    (fun i => hargs i)

omit [M ⊨ Axioms.ACVF] in
private theorem definableFun_vfAdd {α : Type} {P : Set M} {f g : (α → M) → M}
    (hf : P.DefinableFun LRV f) (hg : P.DefinableFun LRV g) :
    P.DefinableFun LRV (fun z => iVFAdd (f z) (g z)) := by
  have h := definableFun_funSym (P := P) Fn.vfAdd ![f, g] (fun i => by
    fin_cases i
    · exact hf
    · exact hg)
  convert h using 1
  funext z
  exact congrArg (Structure.funMap (L := LRV) Fn.vfAdd) (funext fun i => by fin_cases i <;> rfl)

private theorem productLeft_val {hc : CanonicalStructure.IsCanonical (M := M)}
    {B : GammaParameters.Base (M := M)} {k l : ℕ}
    (U : GammaGroundMeasuredVFData hc B k) (V : GammaGroundMeasuredVFData hc B l)
    (p : (U.product V).domain) :
    (gammaGroundMeasuredVFProductLeft U V p).val =
      (p.val.1 ∘ Fin.castAdd l, p.val.2 ∘ Fin.castAdd V.arity) := by
  let u := gammaGroundMixedUnpack U.domain V.domain p
  have hpack : (vfAppend u.val.1.1 u.val.2.1, rvAppend u.val.1.2 u.val.2.2) = p.val := by
    have h := (gammaGroundMixedPack U.domain V.domain).toImage.apply_inverse
      ((gammaGroundMixedPack U.domain V.domain).toImage_bijective
        (gammaGroundMixedPack_injective U.domain V.domain)) p
    exact congrArg Subtype.val h
  change u.val.1 = _
  rw [← hpack]
  exact Prod.ext
    (funext fun i => by simp only [Function.comp_apply, vfAppend, Fin.append_left])
    (funext fun i => by simp only [Function.comp_apply, rvAppend, Fin.append_left])

private def shiftLast {k : ℕ} (x : Fin (k + 1) → VF M) (t : VF M) : Fin (k + 1) → VF M :=
  x + (Pi.single (Fin.last k) t : Fin (k + 1) → VF M)

private theorem shiftLast_last {k : ℕ} (x : Fin (k + 1) → VF M) (t : VF M) :
    shiftLast x t (Fin.last k) = x (Fin.last k) + t := by
  simp only [shiftLast, Pi.add_apply, Pi.single_eq_same]

private theorem shiftLast_of_ne {k : ℕ} (x : Fin (k + 1) → VF M) (t : VF M)
    {i : Fin (k + 1)} (hi : i ≠ Fin.last k) :
    shiftLast x t i = x i := by
  simp only [shiftLast, Pi.add_apply, Pi.single_eq_of_ne hi, add_zero]

private theorem shiftLast_castAdd {k : ℕ} (x : Fin (k + 1) → VF M) (t : VF M) (i : Fin k) :
    shiftLast x t (Fin.castAdd 1 i) = x (Fin.castAdd 1 i) :=
  shiftLast_of_ne x t (by intro h; have := congrArg Fin.val h; simp at this; omega)

private theorem shiftLast_add {k : ℕ} (x : Fin (k + 1) → VF M) (t u : VF M) :
    shiftLast (shiftLast x t) u = shiftLast x (t + u) := by
  simp only [shiftLast, add_assoc, Pi.single_add]

private theorem shiftLast_zero {k : ℕ} (x : Fin (k + 1) → VF M) :
    shiftLast x 0 = x := by
  simp only [shiftLast, Pi.single_zero, add_zero]

private def shiftLastVFMap (P : Set M) (k r : ℕ) (t : VF M) (htP : t.val ∈ P) :
    Map (DefSet.univ (rawMixedSpace (M := M) (k + 1) r) P)
      (DefSet.univ (rawMixedSpace (M := M) (k + 1) r) P) :=
  Map.ofCodes (DefSet.univ (rawMixedSpace (M := M) (k + 1) r) P)
    (fun p => (shiftLast p.1 t, p.2))
    (fun z idx => match idx with
      | Sum.inl i => if i = Fin.last k then iVFAdd (z (Sum.inl i)) t.val else z (Sum.inl i)
      | Sum.inr j => z (Sum.inr j))
    (fun idx => by
      cases idx with
      | inl i =>
        by_cases hi : i = Fin.last k
        · simpa only [hi, ite_true] using
            definableFun_vfAdd (Set.DefinableFun.proj (L := LRV) (A := P) (i := Sum.inl i))
              (definableFun_const_mem htP)
        · simpa only [hi, ite_false] using
            Set.DefinableFun.proj (L := LRV) (A := P) (i := Sum.inl i)
      | inr j => exact Set.DefinableFun.proj LRV)
    (fun c => by
      obtain ⟨⟨x, hx⟩, ⟨s, hs⟩⟩ := c.property
      refine ⟨⟨shiftLast x t, funext fun i => ?_⟩, ⟨s, hs⟩⟩
      have hxi : (x i).val = c.val (Sum.inl i) := congrFun hx i
      by_cases hi : i = Fin.last k
      · subst hi
        change (shiftLast x t (Fin.last k)).val =
          if Fin.last k = Fin.last k then iVFAdd (c.val (Sum.inl (Fin.last k))) t.val
          else c.val (Sum.inl (Fin.last k))
        rw [shiftLast_last, ite_eq_left rfl]
        change iVFAdd (x (Fin.last k)).val t.val = iVFAdd (c.val (Sum.inl (Fin.last k))) t.val
        rw [hxi]
      · change (shiftLast x t i).val =
          if i = Fin.last k then iVFAdd (c.val (Sum.inl i)) t.val else c.val (Sum.inl i)
        rw [shiftLast_of_ne x t hi, ite_eq_right hi, hxi])
    (fun c => by
      apply mixedValues_injective
      rw [mixedValues_decode]
      funext idx
      cases idx with
      | inl i =>
        have hxi : (((rawMixedSpace (M := M) (k + 1) r).decode c).1 i).val = c.val (Sum.inl i) :=
          congrFun (mixedValues_decode c) (Sum.inl i)
        by_cases hi : i = Fin.last k
        · subst hi
          change (if Fin.last k = Fin.last k then iVFAdd (c.val (Sum.inl (Fin.last k))) t.val
              else c.val (Sum.inl (Fin.last k))) =
            (shiftLast ((rawMixedSpace (M := M) (k + 1) r).decode c).1 t (Fin.last k)).val
          rw [ite_eq_left rfl, shiftLast_last, ← hxi]
          rfl
        · change (if i = Fin.last k then iVFAdd (c.val (Sum.inl i)) t.val
              else c.val (Sum.inl i)) =
            (shiftLast ((rawMixedSpace (M := M) (k + 1) r).decode c).1 t i).val
          rw [ite_eq_right hi, shiftLast_of_ne _ t hi]
          exact hxi.symm
      | inr j =>
        exact (congrFun (mixedValues_decode c) (Sum.inr j)).symm)

/-- Given a generically weight-preserving essential bijection `f : U → V` in positive degree
`k + 1`, restrict its source to the fibre interior of its regular measure locus so that the
restriction `g` preserves weights pointwise and represents the induced morphism `φ : U → V`,
while agreeing pointwise with `f` on `g.source`. -/
private theorem pointwiseRestrict_of_generic
    {hc : CanonicalStructure.IsCanonical (M := M)} [CharZero (VF M)]
    {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
    (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)
    (T : PaperBase M) {k : ℕ} {U V : Obj hc T (k + 1)}
    (f : GammaGroundEssentialVFMap U.domain V.domain)
    (hf : f.PreservesGeneric Values.vfValueHom (gammaGroundMeasuredVFWeight U)
      (gammaGroundMeasuredVFWeight V)) :
    ∃ (φ : GammaGroundMeasuredVFHom T.toGammaGroundContext.uncountable.le
        T.toGammaGroundContext.saturated T.toGammaGroundContext.small_real hv U V)
      (g : GammaGroundEssentialVFMap U.domain V.domain),
      RepresentsHom hv T g φ ∧
      f.genericEquiv T.toGammaGroundContext.uncountable.le T.toGammaGroundContext.saturated
        T.toGammaGroundContext.small_real hv (Nat.zero_lt_succ k) = φ.val ∧
      ∀ p : g.source, ∃ hp : p.val ∈ f.source.carrier, (g.map p).val = (f.map ⟨p.val, hp⟩).val := by
  let ctx := T.toGammaGroundContext
  let hn : 0 < k + 1 := Nat.zero_lt_succ k
  let D := gammaGroundRegularMeasureLocus hn f.map (f.sourceForm U.form) (f.targetForm V.form)
  let E := gammaGroundFibreInterior hn D
  have hE : E.carrier ⊆ f.source.carrier :=
    (gammaGroundFibreInterior_subset hn D).trans
      (gammaGroundRegularMeasureLocus_subset hn f.map (f.sourceForm U.form) (f.targetForm V.form))
  have hsmall : DiamondIntegral.Section2.vfDimension (U.domain.sdiff E).carrier <
      ((k + 1 : ℕ) : WithBot ℕ) :=
    gammaGroundFibreInterior_preserves_cofull U.domain D ctx.uncountable.le ctx.saturated
      ctx.small_real hv hn
      (f.regularMeasureLocus_cofull ctx.uncountable.le ctx.saturated ctx.small_real hv hn
        U.form V.form hf)
  let g := f.restrictSource ctx.uncountable.le ctx.saturated ctx.small_real hv hn E hE hsmall
  have hg_pres : g.Preserves Values.vfValueHom
      (gammaGroundMeasuredVFWeight U) (gammaGroundMeasuredVFWeight V) := by
    intro p
    have hpD := gammaGroundFibreInterior_subset hn D p.property
    obtain ⟨q, hq, L, hL, hw⟩ :=
      (mem_gammaGroundRegularMeasureLocus hn f.map (f.sourceForm U.form) (f.targetForm V.form)
        p.val).mp hpD
    let p0 : f.source := ⟨p.val, hE p.property⟩
    have hpq : p0 = q := Subtype.ext hq.symm
    have hJ : HasMixedVFJacobianAt f.map p0 (LinearMap.toMatrix' L).det := by
      rw [hpq]
      obtain ⟨ChartF, hChartF, hder⟩ := hL
      exact ⟨ChartF, hChartF, hder.hasJacobianAt⟩
    refine ⟨(LinearMap.toMatrix' L).det,
      GammaGroundEssentialVFMap.restrictSource_jacobian ctx.uncountable.le ctx.saturated
        ctx.small_real hv hn f E hE hsmall (gammaGroundFibreInterior_open_fibres hn D) p _ hJ, ?_⟩
    rw [← hpq] at hw
    exact hw
  let φ : GammaGroundMeasuredVFHom ctx.uncountable.le ctx.saturated ctx.small_real hv U V :=
    gammaGroundMeasuredOfRepresentative ctx.uncountable.le ctx.saturated ctx.small_real hv hn
      ⟨g, hg_pres⟩
  refine ⟨φ, g, ⟨hg_pres, rfl⟩,
    (GammaGroundEssentialVFMap.genericEquiv_restrictSource ctx.uncountable.le ctx.saturated
      ctx.small_real hv hn f E hE hsmall).symm,
    fun p => ⟨hE p.property, rfl⟩⟩

end Helpers

section Proofs

variable {M : Type} [LRV.Structure M] [M ⊨ Axioms.ACVF]
  (hc : CanonicalStructure.IsCanonical (M := M))
  [CharZero (VF M)] {G : Type} [LinearOrderedCommGroupWithZero G] [Valued (VF M) G]
  (hv : ∀ x y : VF M, VFValued.predV x y ↔ Valued.v x ≤ Valued.v y)

/-- **Example 5.3 (1)** (restriction of `F`): exposes the restricted morphism `φ : W → W'` and
its pointwise-preserving essential bijection agreeing with `F` on its source. -/
theorem exam53_1Restrict : Exam53_1Restrict hc hv := by
  intro S k E E' F hF hZ
  refine ⟨?_, (exam53_1 hc hv S E E' F hF hZ).2⟩
  obtain ⟨Z, hZdim, hZdiff⟩ := hZ
  intro c
  dsimp only
  let T := ext hc S ![c]
  let ctx := T.toGammaGroundContext
  intro W W' hW hW'
  rcases W with ⟨W1, _⟩
  rcases W' with ⟨W1', _⟩
  dsimp only at hW hW' ⊢
  obtain ⟨X, hX, hcX, rfl⟩ := hW
  obtain ⟨X', hX', hcX', rfl⟩ := hW'
  have hST : S.base ≤ T.base := le_ext hc S ![c]
  have hr : S.toGammaGroundContext.base.real ⊆ T.toGammaGroundContext.base.real := hST
  let hg := baseChange_gamma hST
  let A := objBaseChange hc hST E.obj.1
  let A' := objBaseChange hc hST E'.obj.1
  let FT := F.monoBase hr hg
  have hFT : FT.Preserves Values.vfValueHom (gammaGroundMeasuredVFWeight A)
      (gammaGroundMeasuredVFWeight A') := F.preserves_monoBase hr hg hF
  let ZT := Z.monoBase hr hg
  let W0 := A.restrict X hX
  let W0' := A'.restrict X' hX'
  have hdiff_iff (x : FT.source) (hxZ : x.val ∉ ZT.carrier) :
      InMax (E'.ξ ⟨(FT.map x).val, FT.target_subset (FT.map x).property⟩ - c) ↔
        InMax (E.ξ ⟨x.val, FT.source_subset x.property⟩ - c) := by
    have hd : InMax (E'.ξ ⟨(FT.map x).val, FT.target_subset (FT.map x).property⟩ -
        E.ξ ⟨x.val, FT.source_subset x.property⟩) := hZdiff x hxZ
    have hadd : E'.ξ ⟨(FT.map x).val, FT.target_subset (FT.map x).property⟩ - c =
        (E'.ξ ⟨(FT.map x).val, FT.target_subset (FT.map x).property⟩ -
          E.ξ ⟨x.val, FT.source_subset x.property⟩) +
        (E.ξ ⟨x.val, FT.source_subset x.property⟩ - c) := by ring
    rw [hadd]
    exact inMax_add_iff_right hd
  cases k with
  | zero =>
    have hSrcEq : FT.source.carrier = A.domain.carrier := Set.Subset.antisymm FT.source_subset
      (Set.sdiff_eq_empty.mp ((vf_small_zero_iff_empty _).mp FT.source_small))
    have hTarEq : FT.target.carrier = A'.domain.carrier := Set.Subset.antisymm FT.target_subset
      (Set.sdiff_eq_empty.mp ((vf_small_zero_iff_empty _).mp FT.target_small))
    have hZempty : ZT.carrier = ∅ := (vf_small_zero_iff_empty _).mp hZdim
    have hXsub : X.carrier ⊆ FT.source.carrier := hX.trans hSrcEq.symm.subset
    have hX'sub : X'.carrier ⊆ FT.target.carrier := hX'.trans hTarEq.symm.subset
    have hmaps (p : X) : (FT.map ⟨p.val, hXsub p.property⟩).val ∈ X'.carrier := by
      rw [hcX']
      have hp : p.val ∈ E.shiftSet c := hcX ▸ p.property
      obtain ⟨_, hmax⟩ := hp
      refine ⟨FT.target_subset (FT.map ⟨p.val, hXsub p.property⟩).property, ?_⟩
      have hnotZ : p.val ∉ ZT.carrier := by rw [hZempty]; exact Set.notMem_empty _
      exact (hdiff_iff ⟨p.val, hXsub p.property⟩ hnotZ).mpr hmax
    have hinv_maps (q : X') :
        (FT.symm.map ⟨q.val, hX'sub q.property⟩).val ∈ X.carrier := by
      rw [hcX]
      have hq : q.val ∈ E'.shiftSet c := hcX' ▸ q.property
      obtain ⟨_, hmax'⟩ := hq
      let x : FT.source := FT.symm.map ⟨q.val, hX'sub q.property⟩
      have hFx : FT.map x = ⟨q.val, hX'sub q.property⟩ := FT.map.apply_inverse FT.bijective _
      refine ⟨FT.source_subset x.property, ?_⟩
      have hnotZ : x.val ∉ ZT.carrier := by rw [hZempty]; exact Set.notMem_empty _
      apply (hdiff_iff x hnotZ).mp
      have hval : (FT.map x).val = q.val := congrArg Subtype.val hFx
      simpa only [hval] using hmax'
    let gmap : GammaGroundMap W0.domain W0'.domain :=
      (FT.map.restrict hXsub).corestrict hmaps
    let ginv : GammaGroundMap W0'.domain W0.domain :=
      (FT.symm.map.restrict hX'sub).corestrict hinv_maps
    have hgbij : Function.Bijective gmap := by
      refine Function.bijective_iff_has_inverse.mpr ⟨ginv, fun p => ?_, fun q => ?_⟩
      · apply Subtype.ext
        change ((FT.map.inverse FT.bijective) (FT.map ⟨p.val, hXsub p.property⟩)).val = p.val
        rw [FT.map.inverse_apply FT.bijective]
      · apply Subtype.ext
        change (FT.map ((FT.map.inverse FT.bijective) ⟨q.val, hX'sub q.property⟩)).val = q.val
        rw [FT.map.apply_inverse FT.bijective]
    let φ : GammaGroundZeroMeasuredVFHom W0 W0' :=
      ⟨⟨gmap, hgbij⟩, fun p => by
        obtain ⟨J, hJ, hw⟩ := hFT ⟨p.val, hXsub p.property⟩
        have hJ1 : J = 1 := hJ.unique (hasMixedVFJacobianAt_zero_arity FT.map ⟨p.val, hXsub p.property⟩)
        rw [hJ1, map_one, mul_one] at hw
        exact Subtype.ext hw⟩
    let g := gammaEssentialOfBijection φ.bijection
    have hg_pres : g.Preserves Values.vfValueHom
        (gammaGroundMeasuredVFWeight W0) (gammaGroundMeasuredVFWeight W0') := by
      intro p
      refine ⟨1, hasMixedVFJacobianAt_zero_arity g.map p, ?_⟩
      rw [map_one, mul_one]
      exact congrArg Subtype.val (φ.preserves p)
    refine ⟨φ, g, rfl, rfl, ⟨hg_pres, rfl, rfl, fun _ => rfl⟩, fun x => ?_⟩
    exact ⟨hXsub x.property, rfl⟩
  | succ k =>
    let hk : 0 < k + 1 := Nat.succ_pos k
    let U := (W0.domain.inter FT.source).sdiff ZT
    have hUW : U.carrier ⊆ W0.domain.carrier := fun _ h => h.1.1
    have hUsrc : U.carrier ⊆ FT.source.carrier := fun _ h => h.1.2
    have hU_small : DiamondIntegral.Section2.vfDimension (W0.domain.sdiff U).carrier <
        ((k + 1 : ℕ) : WithBot ℕ) := by
      apply gammaGround_small_complement_of_generic W0.domain U
        ctx.uncountable.le ctx.saturated ctx.small_real hv hk
      intro a
      let aA : GammaGroundGeneric A.domain := ⟨⟨a.val.val, hX a.val.property⟩, a.property⟩
      exact ⟨⟨a.val.property,
        gammaGround_mem_of_small_complement FT.source
          ctx.uncountable.le ctx.saturated ctx.small_real hv hk FT.source_small aA⟩,
        gammaGround_independent_not_mem ZT
          ctx.uncountable.le ctx.saturated ctx.small_real hv hk hZdim a.val.val a.property⟩
    let Gmap : GammaGroundMap U FT.target := FT.map.restrict hUsrc
    have hGinj : Function.Injective Gmap := by
      intro p q hpq
      exact Subtype.ext (congrArg (fun x : FT.source => x.val) (FT.bijective.injective hpq))
    let V := Gmap.image
    have hVW' : V.carrier ⊆ W0'.domain.carrier := by
      rintro y ⟨u, rfl⟩
      change (FT.map ⟨u.val, hUsrc u.property⟩).val ∈ X'.carrier
      rw [hcX']
      have huW : u.val ∈ E.shiftSet c := hcX ▸ u.property.1.1
      obtain ⟨_, hmax⟩ := huW
      refine ⟨FT.target_subset (FT.map ⟨u.val, hUsrc u.property⟩).property, ?_⟩
      exact (hdiff_iff ⟨u.val, hUsrc u.property⟩ u.property.2).mpr hmax
    have hV_small : DiamondIntegral.Section2.vfDimension (W0'.domain.sdiff V).carrier <
        ((k + 1 : ℕ) : WithBot ℕ) := by
      apply gammaGround_small_complement_of_generic W0'.domain V
        ctx.uncountable.le ctx.saturated ctx.small_real hv hk
      intro b
      let bA' : GammaGroundGeneric A'.domain := ⟨⟨b.val.val, hX' b.val.property⟩, b.property⟩
      let aA : GammaGroundGeneric A.domain :=
        (FT.genericEquiv ctx.uncountable.le ctx.saturated ctx.small_real hv hk).symm bA'
      have ha_src : aA.val.val ∈ FT.source.carrier :=
        gammaGround_mem_of_small_complement FT.source
          ctx.uncountable.le ctx.saturated ctx.small_real hv hk FT.source_small aA
      have ha_notZ : aA.val.val ∉ ZT.carrier :=
        gammaGround_independent_not_mem ZT
          ctx.uncountable.le ctx.saturated ctx.small_real hv hk hZdim aA.val.val aA.property
      have hFab : (FT.map ⟨aA.val.val, ha_src⟩).val = b.val.val := by
        have he := (FT.genericEquiv ctx.uncountable.le ctx.saturated ctx.small_real hv hk).apply_symm_apply bA'
        exact congrArg (fun z : GammaGroundGeneric A'.domain => z.val.val) he
      have ha_W : aA.val.val ∈ W0.domain.carrier := by
        change aA.val.val ∈ X.carrier
        rw [hcX]
        refine ⟨aA.val.property, ?_⟩
        apply (hdiff_iff ⟨aA.val.val, ha_src⟩ ha_notZ).mp
        have hbW : b.val.val ∈ E'.shiftSet c := hcX' ▸ b.val.property
        obtain ⟨_, hmax'⟩ := hbW
        simpa only [hFab] using hmax'
      exact ⟨⟨aA.val.val, ⟨ha_W, ha_src⟩, ha_notZ⟩, hFab⟩
    let g₀ : GammaGroundEssentialVFMap W0.domain W0'.domain :=
      ⟨U, V, hUW, hVW', hU_small, hV_small, Gmap.toImage, Gmap.toImage_bijective hGinj⟩
    have hg₀_pres : g₀.PreservesGeneric Values.vfValueHom
        (gammaGroundMeasuredVFWeight W0) (gammaGroundMeasuredVFWeight W0') := by
      intro p hp
      obtain ⟨J, hJ, hw⟩ := hFT ⟨p.val, hUsrc p.property⟩
      obtain ⟨_, _, ⟨δ, hδ⟩, _⟩ := gammaGround_differentiable_of_independent
        ctx.uncountable.le ctx.saturated ctx.small_real hv (GammaGroundMap.id U) p hp
      obtain ⟨ChartF, ⟨ρ, hρ⟩, hder⟩ := hJ
      have hchart : IsVFChartAt g₀.map p ChartF := by
        refine ⟨max ρ δ, fun x hx => ?_⟩
        obtain ⟨hxU, _⟩ := hδ x (vfBall_anti (le_max_right _ _) hx)
        obtain ⟨_, hFchart⟩ := hρ x (vfBall_anti (le_max_left _ _) hx)
        exact ⟨hxU, hFchart⟩
      exact ⟨J, ⟨ChartF, hchart, hder⟩, hw⟩
    obtain ⟨φ, g, hrep, _, hagrees⟩ := pointwiseRestrict_of_generic hv T g₀ hg₀_pres
    refine ⟨φ, g, rfl, rfl, hrep, fun x => ?_⟩
    obtain ⟨hxU, hgx⟩ := hagrees x
    exact ⟨hUsrc hxU, hgx⟩

/-- **Example 5.3 (2)** (translation isomorphism and cancellation rule): exposes the morphism
`φ : W → W'` induced by `z ↦ z + t`, its global bijection on the whole domain of `W`, and its
pointwise-preserving essential bijection representative. -/
theorem exam53_2Translate : Exam53_2Translate hc hv := by
  intro S k E
  refine ⟨(exam53_2 hc hv S E).1, fun E' hplus => ⟨?_, (exam53_2 hc hv S E).2 E' hplus⟩⟩
  rcases E' with ⟨obj', phase'⟩
  obtain ⟨hobj, _, hξ⟩ := hplus
  dsimp only at hobj
  subst hobj
  intro c t ht
  dsimp only
  let T := ext hc S ![c, t]
  let ctx := T.toGammaGroundContext
  intro W W' hW hW'
  rcases W with ⟨W1, _⟩
  rcases W' with ⟨W1', _⟩
  dsimp only at hW hW' ⊢
  obtain ⟨Xc, hXc, hcXc, rfl⟩ := hW
  obtain ⟨Xct, hXct, hcXct, rfl⟩ := hW'
  have hST : S.base ≤ T.base := le_ext hc S ![c, t]
  have htT : t.val ∈ (T.base : Set M) := S.mem_extend hc (vfTup ![c, t]) (vfTup_iVF ![c, t]) 1
  have hntT : (-t).val ∈ (T.base : Set M) := vf_neg_mem_base T htT
  have hMemShift : ∀ (u : VF M) (hu : InO u) (c₁ c₂ : VF M) (hc12 : c₂ = c₁ + u)
      (p : (rawMixedSpace (M := M) (k + 1) (E.obj.1.product (objO hc S)).arity).Carrier),
      p ∈ (ExpDatum.mk (bddProduct hc S E.obj ⟨objO hc S, objO_bounded hc S⟩) phase').shiftSet c₁ →
      (shiftLast p.1 u, p.2) ∈
        (ExpDatum.mk (bddProduct hc S E.obj ⟨objO hc S, objO_bounded hc S⟩) phase').shiftSet c₂ := by
    intro u hu c₁ c₂ hc12 p ⟨hpdom, hpmax⟩
    have hdom' := (mem_gammaGroundMixedProductDomain E.obj.1.domain (objO hc S).domain p).mp hpdom
    have hlast : shiftLast p.1 u (Fin.last k) = p.1 (Fin.last k) + u := shiftLast_last p.1 u
    have hcast (i : Fin k) : shiftLast p.1 u (Fin.castAdd 1 i) = p.1 (Fin.castAdd 1 i) :=
      shiftLast_castAdd p.1 u i
    have hdom2 : (shiftLast p.1 u, p.2) ∈
        (bddProduct hc S E.obj ⟨objO hc S, objO_bounded hc S⟩).1.domain.carrier := by
      refine (mem_gammaGroundMixedProductDomain E.obj.1.domain (objO hc S).domain _).mpr ⟨?_, ?_⟩
      · convert hdom'.1 using 1
        exact Prod.ext (funext hcast) rfl
      · change InO (shiftLast p.1 u (Fin.natAdd k 0))
        have hna : Fin.natAdd k (0 : Fin 1) = Fin.last k := Fin.ext (Nat.add_zero k)
        rw [hna, hlast]
        have ho : InO (p.1 (Fin.last k)) := by
          have := hdom'.2
          change InO (p.1 (Fin.natAdd k 0)) at this
          rwa [hna] at this
        exact inO_add ho hu
    refine ⟨hdom2, ?_⟩
    let q : E.obj.1.domain := ⟨(p.1 ∘ Fin.castAdd 1, p.2 ∘ Fin.castAdd 0), hdom'.1⟩
    have hξ1 := hξ ⟨p, hpdom⟩ q (fun _ => rfl) (fun _ => rfl)
    have hξ2 := hξ ⟨(shiftLast p.1 u, p.2), hdom2⟩ q
      (fun i => (hcast i).symm) (fun _ => rfl)
    rw [hξ2]
    dsimp only
    rw [hlast, hc12]
    have hsub : ExpDatum.ξ E q + (p.1 (Fin.last k) + u) - (c₁ + u) =
        ExpDatum.ξ E q + p.1 (Fin.last k) - c₁ := by ring
    rw [hsub, ← hξ1]
    exact hpmax
  let A0 : Obj hc T (k + 1) := (objBaseChange hc hST (E.obj.1.product (objO hc S))).restrict Xc hXc
  let B0 : Obj hc T (k + 1) := (objBaseChange hc hST (E.obj.1.product (objO hc S))).restrict Xct hXct
  let τ0 : GammaGroundMap A0.domain B0.domain :=
    GammaGroundMap.ofGlobal A0.domain B0.domain
      (shiftLastVFMap (T.base : Set M) k (E.obj.1.product (objO hc S)).arity t htT)
      (fun a => hcXct.symm ▸ hMemShift t ht c (c + t) rfl a.val (hcXc ▸ a.property))
  let σ0 : GammaGroundMap B0.domain A0.domain :=
    GammaGroundMap.ofGlobal B0.domain A0.domain
      (shiftLastVFMap (T.base : Set M) k (E.obj.1.product (objO hc S)).arity (-t) hntT)
      (fun b => hcXc.symm ▸ hMemShift (-t) (inO_neg ht) (c + t) c (by ring) b.val (hcXct ▸ b.property))
  have hτ0_bij : Function.Bijective τ0 := by
    refine Function.bijective_iff_has_inverse.mpr ⟨σ0, fun a => ?_, fun b => ?_⟩
    · apply Subtype.ext
      change (shiftLast (shiftLast a.val.1 t) (-t), a.val.2) = a.val
      refine Prod.ext ?_ rfl
      rw [shiftLast_add, add_neg_cancel, shiftLast_zero]
    · apply Subtype.ext
      change (shiftLast (shiftLast b.val.1 (-t)) t, b.val.2) = b.val
      refine Prod.ext ?_ rfl
      rw [shiftLast_add, neg_add_cancel, shiftLast_zero]
  have hτ0_form (a : A0.domain) :
      gammaGroundFormValue A0.form a = gammaGroundFormValue B0.form (τ0 a) := by
    change gammaGroundFormValue (E.obj.1.product (objO hc S)).form ⟨a.val, hXc a.property⟩ =
      gammaGroundFormValue (E.obj.1.product (objO hc S)).form ⟨(τ0 a).val, hXct (τ0 a).property⟩
    rw [GammaGroundMeasuredVFData.product_form, GammaGroundMeasuredVFData.product_form,
      objO_form, objO_form, mul_one, mul_one]
    congr 1
    apply Subtype.ext
    rw [productLeft_val, productLeft_val]
    refine Prod.ext (funext fun i => ?_) rfl
    exact (shiftLast_castAdd a.val.1 t i).symm
  let τ : GammaGroundBijection A0.domain B0.domain := ⟨τ0, hτ0_bij⟩
  let e0 := gammaEssentialOfBijection τ
  have hpres : e0.PreservesGeneric Values.vfValueHom
      (gammaGroundMeasuredVFWeight A0) (gammaGroundMeasuredVFWeight B0) := by
    intro p hp
    obtain ⟨_, _, ⟨ρ, hρ⟩, _⟩ := gammaGround_differentiable_of_independent
      ctx.uncountable.le ctx.saturated ctx.small_real hv (GammaGroundMap.id A0.domain) p hp
    let v : Fin (k + 1) → VF M := Pi.single (Fin.last k) t
    have hchart : IsVFChartAt τ0 p (fun x => x + v) := by
      refine ⟨ρ, fun x hx => ?_⟩
      obtain ⟨ha, _⟩ := hρ x hx
      exact ⟨ha, rfl⟩
    have hder : HasVFDerivativeAt (fun x : Fin (k + 1) → VF M => x + v) p.val.1 LinearMap.id :=
      hasVFDerivativeAt_affine
        (LinearMap.id : (Fin (k + 1) → VF M) →ₗ[VF M] (Fin (k + 1) → VF M)) v p.val.1
    refine ⟨1, ⟨_, hchart, ?_⟩, ?_⟩
    · simpa only [LinearMap.toMatrix'_id, Matrix.det_one] using hder.hasJacobianAt
    · simp only [map_one, mul_one]
      exact congrArg Subtype.val (hτ0_form p)
  obtain ⟨φ, g, hrep, hgen, hagrees⟩ := pointwiseRestrict_of_generic hv T e0 hpres
  have hτ_shift (p : A0.domain) : IsLastShift rfl t p.val (τ.map p).val :=
    ⟨fun i => shiftLast_castAdd p.val.1 t i, shiftLast_last p.val.1 t, fun _ => rfl⟩
  refine ⟨φ, g, τ, rfl, hrep, hgen, fun p => ?_, hτ_shift⟩
  obtain ⟨hp, hgp⟩ := hagrees p
  rw [hgp]
  exact hτ_shift ⟨p.val, hp⟩

end Proofs

end SpecializingHK.PaperII.Section5
