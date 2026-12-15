import SpecializingHK.PaperIII.Section4.FibreDetectionAux7
import Mathlib.Algebra.Group.AddChar
import Mathlib.Analysis.Complex.Basic

/-! Finite-field sums of phase graphs and their behaviour under cancellation witnesses. -/

set_option autoImplicit false

noncomputable section

open FirstOrder FirstOrder.Language FirstOrder.Ring

namespace SpecializingHK.PaperIII.Section4

namespace FibreFormula

variable {k M F : Type} [Field F] [Fintype F] [Field M] [Algebra F M]
  [(Language.ring[[k]]).Structure M] {m n d : ℕ}

/-- The phase graph on finite-field tuples, using the interpretation in an extension field. -/
def finiteGraph (a : Fin m → F) (φ : FibreFormula k m (Fin (n + 1))) :
    Set ((Fin n → F) × F) :=
  {p | φ.fibre (algebraMap F M ∘ a)
    (Fin.snoc (algebraMap F M ∘ p.1) (algebraMap F M p.2))}

private theorem map_snoc {A B : Type} (j : A → B) (x : Fin n → A) (z : A) :
    j ∘ Fin.snoc x z = Fin.snoc (j ∘ x) (j z) := by
  funext i
  induction i using Fin.lastCases <;> simp [Function.comp_def]

/-- The exponential sum over the rational points of a phase graph. -/
noncomputable def finiteSum (a : Fin m → F) (φ : FibreFormula k m (Fin (n + 1)))
    (χ : AddChar F ℂ) : ℂ := by
  classical
  exact ∑ p : (Fin n → F) × F, if p ∈ φ.finiteGraph (M := M) a then χ p.2 else 0

private theorem sum_congr_bij {A B : Type} [Fintype A] [Fintype B]
    (S : Set A) (U : Set B) (e : S ≃ U) (f : A → ℂ) (g : B → ℂ)
    (h : ∀ x : S, f x = g (e x)) :
    (∑ x : A, @ite ℂ (x ∈ S) (Classical.propDecidable _) (f x) 0) =
      ∑ y : B, @ite ℂ (y ∈ U) (Classical.propDecidable _) (g y) 0 := by
  classical
  rw [← Finset.sum_filter, ← Finset.sum_filter]
  refine Finset.sum_bij (fun x hx => (e ⟨x, (Finset.mem_filter.mp hx).2⟩).val) ?_ ?_ ?_ ?_
  · intro x hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (e ⟨x, (Finset.mem_filter.mp hx).2⟩).property⟩
  · intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext hxy))
  · intro y hy
    let x := e.symm ⟨y, (Finset.mem_filter.mp hy).2⟩
    exact ⟨x.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩,
      congrArg Subtype.val (e.apply_symm_apply _)⟩
  · intro x hx
    exact h ⟨x, (Finset.mem_filter.mp hx).2⟩

variable [CompatibleRing M] [(Language.ring.lhomWithConstants k).IsExpansionOn M]

private theorem map_pad (x : Fin n → F) (t : F) :
    algebraMap F M ∘ pad (d := d) t x =
      pad (algebraMap F M t) (algebraMap F M ∘ x) := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [pad, Function.comp_apply]
  | cast i =>
    by_cases hi : (i : ℕ) < n <;> simp [pad, Function.comp_apply, hi]

private theorem pad_injective {A : Type} [CommRing A] {r s : ℕ} (h : r ≤ s) (t : A) :
    Function.Injective (pad (n := r) (d := s) t) := by
  intro x y hxy
  funext i
  have hh := congrFun hxy (Fin.castSucc (Fin.castLE h i))
  simpa only [pad, Fin.snoc_castSucc, Fin.val_castLE, i.isLt, dite_true, Fin.eta] using hh

private theorem map_pad_eq_iff {r s : ℕ} (h : r ≤ s) (t : F) (v : Fin (s + 1) → F)
    (x : Fin r → M) : algebraMap F M ∘ v = pad (algebraMap F M t) x ↔
      ∃ y : Fin r → F, x = algebraMap F M ∘ y ∧ v = pad t y := by
  constructor
  · intro hv
    let y : Fin r → F := v ∘ (fun i => (Fin.castLE h i).castSucc)
    have he : x = algebraMap F M ∘ y := by
      have hh := congrArg (fun w => w ∘ (fun i => (Fin.castLE h i).castSucc)) hv
      simpa only [pad_read, y, Function.comp_assoc] using hh.symm
    refine ⟨y, he, ?_⟩
    funext i
    apply (algebraMap F M).injective
    have hh := congrFun (hv.trans (congrArg (pad (algebraMap F M t)) he)) i
    simpa only [← map_pad, Function.comp_apply] using hh
  · rintro ⟨y, rfl, rfl⟩
    exact map_pad y t

private theorem finiteGraph_add (a : Fin m → F) (φ : FibreFormula k m (Fin (n + 1)))
    (θ : FibreFormula k m (Fin (d + 1))) (p : (Fin (max n d + 1) → F) × F) :
    p ∈ (φ.add θ).finiteGraph (M := M) a ↔
      (∃ x, (x, p.2) ∈ φ.finiteGraph (M := M) a ∧ p.1 = pad 0 x) ∨
      (∃ y, (y, p.2) ∈ θ.finiteGraph (M := M) a ∧ p.1 = pad 1 y) := by
  change (φ.add θ).fibre _ (Fin.snoc _ _) ↔ _
  rw [fibre_add]
  simp only [← map_zero (algebraMap F M), ← map_one (algebraMap F M),
    map_pad_eq_iff (le_max_left n d), map_pad_eq_iff (le_max_right n d)]
  constructor
  · rintro (⟨_, hx, y, rfl, hy⟩ | ⟨_, hx, y, rfl, hy⟩)
    · exact Or.inl ⟨y, hx, hy⟩
    · exact Or.inr ⟨y, hx, hy⟩
  · rintro (⟨y, hy, he⟩ | ⟨y, hy, he⟩)
    · exact Or.inl ⟨_, hy, y, rfl, he⟩
    · exact Or.inr ⟨_, hy, y, rfl, he⟩

/-- The exponential sum of a disjoint union is the sum of the two exponential sums. -/
theorem finiteSum_add (a : Fin m → F) (φ : FibreFormula k m (Fin (n + 1)))
    (θ : FibreFormula k m (Fin (d + 1))) (χ : AddChar F ℂ) :
    (φ.add θ).finiteSum (M := M) a χ =
      φ.finiteSum (M := M) a χ + θ.finiteSum (M := M) a χ := by
  classical
  let S := φ.finiteGraph (M := M) a
  let U := θ.finiteGraph (M := M) a
  let V := (φ.add θ).finiteGraph (M := M) a
  let W : Set (((Fin n → F) × F) ⊕ ((Fin d → F) × F)) :=
    {p | Sum.elim (· ∈ S) (· ∈ U) p}
  let f : W → V := fun p =>
    match p.val, p.property with
    | .inl x, hx => ⟨(pad 0 x.1, x.2), (finiteGraph_add a φ θ _).mpr (Or.inl ⟨_, hx, rfl⟩)⟩
    | .inr x, hx => ⟨(pad 1 x.1, x.2), (finiteGraph_add a φ θ _).mpr (Or.inr ⟨_, hx, rfl⟩)⟩
  have htag (x : Fin n → F) (y : Fin d → F) :
      (pad (d := max n d) 0 x) ≠ pad 1 y := by
    intro h
    exact zero_ne_one (by simpa only [pad, Fin.snoc_last] using congrFun h (Fin.last (max n d)))
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨x | x, hx⟩ ⟨y | y, hy⟩ h
      all_goals have hh := congrArg Subtype.val h
      · change (pad (d := max n d) 0 x.1, x.2) = (pad 0 y.1, y.2) at hh
        exact Subtype.ext (congrArg Sum.inl (Prod.ext
          (pad_injective (le_max_left n d) 0 (congrArg Prod.fst hh)) (congrArg (fun p : (Fin (max n d + 1) → F) × F => p.2) hh)))
      · exact (htag x.1 y.1 (congrArg Prod.fst hh)).elim
      · exact (htag y.1 x.1 (congrArg Prod.fst hh).symm).elim
      · change (pad (d := max n d) 1 x.1, x.2) = (pad 1 y.1, y.2) at hh
        exact Subtype.ext (congrArg Sum.inr (Prod.ext
          (pad_injective (le_max_right n d) 1 (congrArg Prod.fst hh)) (congrArg (fun p : (Fin (max n d + 1) → F) × F => p.2) hh)))
    · intro ⟨p, hp⟩
      rcases (finiteGraph_add a φ θ p).mp hp with ⟨x, hx, he⟩ | ⟨y, hy, he⟩
      · exact ⟨⟨.inl (x, p.2), hx⟩, Subtype.ext (Prod.ext he.symm rfl)⟩
      · exact ⟨⟨.inr (y, p.2), hy⟩, Subtype.ext (Prod.ext he.symm rfl)⟩
  unfold finiteSum
  rw [← sum_congr_bij W V (Equiv.ofBijective f hf)
    (Sum.elim (fun p => χ p.2) (fun p => χ p.2)) (fun p => χ p.2) (by
      rintro ⟨x | x, hx⟩ <;> rfl)]
  rw [Fintype.sum_sum_type]
  rfl

/-- A phase graph times the line has zero exponential sum for a nontrivial character. -/
theorem finiteSum_timesLine (a : Fin m → F) (φ : FibreFormula k m (Fin (n + 1)))
    (χ : AddChar F ℂ) (hχ : χ ≠ 1) : φ.timesLine.finiteSum (M := M) a χ = 0 := by
  classical
  let e : (((Fin n → F) × F) × F) ≃ ((Fin (n + 1) → F) × F) :=
    { toFun := fun p => (Fin.snoc p.1.1 p.2, p.1.2 + p.2)
      invFun := fun p => ((Fin.init p.1, p.2 - p.1 (Fin.last n)), p.1 (Fin.last n))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  unfold finiteSum
  rw [← e.sum_comp]
  have hmem (p : ((Fin n → F) × F) × F) :
      e p ∈ φ.timesLine.finiteGraph (M := M) a ↔ p.1 ∈ φ.finiteGraph (M := M) a := by
    change φ.timesLine.fibre _ (Fin.snoc (algebraMap F M ∘ Fin.snoc p.1.1 p.2)
      (algebraMap F M (p.1.2 + p.2))) ↔ _
    rw [fibre_timesLine, map_snoc]
    simp only [Fin.init_snoc, Fin.snoc_last, map_add, add_sub_cancel_right]
    rfl
  rw [Fintype.sum_prod_type]
  simp only [hmem]
  apply Finset.sum_eq_zero
  intro p _
  by_cases h : p ∈ φ.finiteGraph (M := M) a
  · simp only [h, ite_true]
    change ∑ z : F, χ (p.2 + z) = 0
    simp only [AddChar.map_add_eq_mul, ← Finset.mul_sum, AddChar.sum_eq_zero_of_ne_one hχ, mul_zero]
  · simp [h]


private theorem append_comp {A B : Type} (j : A → B) (x : Fin n → A) (y : Fin d → A) :
    j ∘ Fin.append x y = Fin.append (j ∘ x) (j ∘ y) := by
  funext i
  induction i using Fin.addCases <;> simp [Function.comp_apply]

/-- A phase-preserving bijection over the extension, invariant under Frobenius, induces equality
of exponential sums over the finite field. -/
theorem finiteSum_eq_of_iso (a : Fin m → F) (φ : FibreFormula k m (Fin (n + 1)))
    (θ : FibreFormula k m (Fin (d + 1))) (G : FibreFormula k m (Fin (n + d)))
    (σ : M → M) (hσ : ∀ x : F, σ (algebraMap F M x) = algebraMap F M x)
    (hfix : ∀ x : M, σ x = x → x ∈ Set.range (algebraMap F M))
    (hG : ∀ v, G.fibre (algebraMap F M ∘ a) v → G.fibre (algebraMap F M ∘ a) (σ ∘ v))
    (hφ : φ.WellFormedAt true (algebraMap F M ∘ a))
    (hθ : θ.WellFormedAt true (algebraMap F M ∘ a))
    (hiso : φ.IsIsoAt θ G (algebraMap F M ∘ a)) (χ : AddChar F ℂ) :
    φ.finiteSum (M := M) a χ = θ.finiteSum (M := M) a χ := by
  classical
  let j := algebraMap F M
  let b := j ∘ a
  let S := φ.finiteGraph (M := M) a
  let U := θ.finiteGraph (M := M) a
  have hσj {r : ℕ} (x : Fin r → F) : σ ∘ j ∘ x = j ∘ x := funext fun i => hσ (x i)
  have fixed_tuple {r : ℕ} (v : Fin r → M) (hv : σ ∘ v = v) :
      ∃ x : Fin r → F, j ∘ x = v := by
    have hh (i : Fin r) := hfix (v i) (congrFun hv i)
    choose x hx using hh
    exact ⟨x, funext hx⟩
  let relates (x : S) (y : U) : Prop :=
    G.fibre b (Fin.append (j ∘ x.val.1) (j ∘ y.val.1))
  have phase (x : S) (y : U) (hxy : relates x y) : x.val.2 = y.val.2 := by
    obtain ⟨z, hz, hz'⟩ := hiso.phase _ _ hxy
    apply j.injective
    exact (hφ.unique _ _ _ x.property hz).trans (hθ.unique _ _ _ hz' y.property)
  have hleft (x : S) : ∃! y : U, relates x y := by
    obtain ⟨v, hv, hu⟩ := hiso.left (j ∘ x.val.1) ⟨j x.val.2, x.property⟩
    have hfv : σ ∘ v = v := hu _ (by
      have h := hG _ hv
      rwa [append_comp, hσj] at h)
    obtain ⟨y, hy⟩ := fixed_tuple v hfv
    obtain ⟨z, hx, hz⟩ := hiso.phase _ _ hv
    have hz' : z = j x.val.2 := hφ.unique _ _ _ hx x.property
    have hyU : (y, x.val.2) ∈ U := by
      change θ.fibre b (Fin.snoc (j ∘ y) (j x.val.2))
      simpa only [hy, hz'] using hz
    let y' : U := ⟨(y, x.val.2), hyU⟩
    have hxy : relates x y' := by
      change G.fibre b (Fin.append (j ∘ x.val.1) (j ∘ y))
      rwa [hy]
    refine ⟨y', hxy, fun w hw => Subtype.ext (Prod.ext ?_ (phase x w hw).symm)⟩
    funext i
    apply j.injective
    exact (congrFun (hu _ hw) i).trans (congrFun hy i).symm
  have hright (y : U) : ∃! x : S, relates x y := by
    obtain ⟨v, hv, hu⟩ := hiso.right (j ∘ y.val.1) ⟨j y.val.2, y.property⟩
    have hfv : σ ∘ v = v := hu _ (by
      have h := hG _ hv
      rwa [append_comp, hσj] at h)
    obtain ⟨x, hx⟩ := fixed_tuple v hfv
    obtain ⟨z, hz, hy⟩ := hiso.phase _ _ hv
    have hz' : z = j y.val.2 := hθ.unique _ _ _ hy y.property
    have hxS : (x, y.val.2) ∈ S := by
      change φ.fibre b (Fin.snoc (j ∘ x) (j y.val.2))
      simpa only [hx, hz'] using hz
    let x' : S := ⟨(x, y.val.2), hxS⟩
    have hxy : relates x' y := by
      change G.fibre b (Fin.append (j ∘ x) (j ∘ y.val.1))
      rwa [hx]
    refine ⟨x', hxy, fun w hw => Subtype.ext (Prod.ext ?_ (phase w y hw))⟩
    funext i
    apply j.injective
    exact (congrFun (hu _ hw) i).trans (congrFun hx i).symm
  let f (x : S) : U := (hleft x).choose
  have hf (x : S) : relates x (f x) := (hleft x).choose_spec.1
  have hbij : Function.Bijective f := by
    constructor
    · intro x x' he
      exact (hright (f x')).unique (he ▸ hf x) (hf x')
    · intro y
      exact ⟨(hright y).choose, (hleft (hright y).choose).unique (hf _) (hright y).choose_spec.1⟩
  exact sum_congr_bij S U (Equiv.ofBijective f hbij) (fun p => χ p.2) (fun p => χ p.2)
    (fun x => congrArg χ (phase x _ (hf x)))

/-- A cancellation witness gives equal sums after the common and exponential summands cancel. -/
theorem finiteSum_eq_of_valid (a : Fin m → F) (φ : FibreFormula k m (Fin (n + 1)))
    (θ : FibreFormula k m (Fin (d + 1))) (w : FibreWitness k m n d true)
    (σ : M → M) (hσ : ∀ x : F, σ (algebraMap F M x) = algebraMap F M x)
    (hfix : ∀ x : M, σ x = x → x ∈ Set.range (algebraMap F M))
    (hG : ∀ v, w.bijection.fibre (algebraMap F M ∘ a) v →
      w.bijection.fibre (algebraMap F M ∘ a) (σ ∘ v))
    (hφ : φ.WellFormedAt true (algebraMap F M ∘ a))
    (hθ : θ.WellFormedAt true (algebraMap F M ∘ a))
    (hw : (w.valid φ θ).Realize (algebraMap F M ∘ a)) (χ : AddChar F ℂ) (hχ : χ ≠ 1) :
    φ.finiteSum (M := M) a χ = θ.finiteSum (M := M) a χ := by
  obtain ⟨hC, hN, hP, hIso⟩ := (w.realize_valid φ θ _).mp hw
  have h := finiteSum_eq_of_iso a (w.left φ) (w.right θ) w.bijection σ hσ hfix hG
    (hφ.add (hN.timesLine.add hC)) (hθ.add (hP.timesLine.add hC)) hIso χ
  change (φ.add (w.negative.timesLine.add w.common)).finiteSum (M := M) a χ =
    (θ.add (w.positive.timesLine.add w.common)).finiteSum (M := M) a χ at h
  simp only [finiteSum_add, finiteSum_timesLine _ _ _ hχ, zero_add] at h
  exact add_right_cancel h

end FibreFormula

end SpecializingHK.PaperIII.Section4
