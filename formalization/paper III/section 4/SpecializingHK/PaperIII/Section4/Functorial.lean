import SpecializingHK.PaperIII.Section4.K0Ring
import SpecializingHK.PaperIII.Section4.FunctorialAux1
import SpecializingHK.PaperIII.Section4.FunctorialAux2

/-!
# Paper III, Section 4: fibres, push-forward, pull-back, base change

For constructible sets `D', D` over `k` and a morphism `ρ : D' → D` (`ConsSet.Hom`):

* `K0.fibre p : K0 D e →+* K0 (pt κ(p)) e`, the fibre at a scheme point `p` of `D`:
  `[Y → D, g] ↦ [(Y ×_{𝔸^m} Spec κ(p))_red, g]`;
* `K0.push ρ : K0 D' e →+ K0 D e`, `[Y → D', g] ↦ [Y → D' → D, g]` (`ρ_!`), and `K0.pi`, the
  push-forward to the point (`π_!`, forgetting the map);
* `K0.pull ρ : K0 D e →+* K0 D' e` (`ρ^*`): `[Y → D, g] ↦ ∑_j [(Y ×_{𝔸^m} S_j)_red → D', g ∘ pr₁]`
  for the chosen partition `S_j` of `D'` into locally closed pieces;
* `K0.baseChange k'`: base change `K0 (pt k) e → K0 (pt k') e` along a field extension;
* `K0.star`: the involution `[Y → D, g] ↦ [Y → D, -g]` of `K_0^exp(Var_D)`;
* `K0.phaseMap`: `P[Y → 𝔸^m × 𝔸^h] = [Y → 𝔸^m, d ∘ ρ]` for a coordinate `d` of `𝔸^h`;
* `K0.consClass ρ = ρ_!(1_{D'})`: the class `[D' → D]` of a constructible set over `D`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open DiamondIntegral.Section5

namespace SpecializingHK.PaperIII.Section4

variable {k : Type} [Field k] {e : Bool}

/-! ### Fibres -/

/-- The fibre at `p` of an admissible generator. -/
def Adm.fibre {D : ConsSet k} (Y : Adm D e) (p : Aff k D.dim) :
    Adm (ConsSet.pt (ResField D.dim p)) e :=
  ⟨Y.1.fibre p, RelVar.fibre_admissible Y.1 Y.2 p⟩

namespace K0

variable {D D' : ConsSet k}

/-- The fibre map at a scheme point `p` of `D`, additive. -/
def fibreAdd (p : Aff k D.dim) : K0 D e →+ K0 (ConsSet.pt (ResField D.dim p)) e :=
  lift (fun Y => cls (Y.fibre p)) (by
    intro r hr
    cases hr with
    | iso Y Y' f =>
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact cls_iso _ _ (RelVar.fibreIso f p)
    | empty Y h =>
      rw [FreeAbelianGroup.lift_apply_of]
      apply cls_empty
      exact ⟨fun z => h.elim (reducedPullbackFst Y.1.map ((Aff k D.dim).fromSpecResidueField p) z)⟩
    | scissor X Y Z c =>
      rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      exact cls_scissor _ _ _ (RelVar.fibreScissor c p)
    | exp he Y =>
      rw [FreeAbelianGroup.lift_apply_of]
      have hiso := RelVar.fibreTimesLineIso Y.1 p
      rw [cls_iso _ ⟨(Y.1.fibre p).timesLine, Or.inl he⟩ hiso]
      exact cls_timesLine he (Y.fibre p))

/-- The **fibre** at a scheme point `p` of `D`, a ring homomorphism
`K0 D e → K0 (pt κ(p)) e`. -/
def fibre (p : D.carrier) : K0 D e →+* K0 (ConsSet.pt (ResField D.dim p.1)) e :=
  { fibreAdd p.1 with
    map_one' := by
      change fibreAdd p.1 (∑ i : D.partition.index, cls (D.pieceAdm e i)) = 1
      rw [map_sum, one_pt_eq_cls]
      obtain ⟨i₀, hi₀, huniq⟩ := (D.partition.partition p.1).mp p.2
      rw [Finset.sum_eq_single i₀]
      · change cls ((D.pieceAdm e i₀).fibre p.1) = cls (ConsSet.ptAdm (ResField D.dim p.1) e)
        exact RelVar.fibre_piece_cls_of_mem i₀ p.1 hi₀
      · intro i _ hne
        change cls ((D.pieceAdm e i).fibre p.1) = 0
        apply cls_empty
        apply RelVar.fibre_isEmpty_of_not_mem
        intro hmem
        change p.1 ∈ Set.range (reducedLocallyClosedInclusion (D.partition.piece i)
          (D.partition.locallyClosed i)) at hmem
        rw [reducedLocallyClosedInclusion_range] at hmem
        exact hne (huniq i hmem)
      · intro h
        exact absurd (Finset.mem_univ i₀) h
    map_mul' := by
      intro x y
      change fibreAdd p.1 (x * y) = fibreAdd p.1 x * fibreAdd p.1 y
      induction x using induction_on with
      | zero => simp
      | add a b ha hb => simp [add_mul, map_add, ha, hb]
      | neg a ha => simp [neg_mul, map_neg, ha]
      | cls Y =>
        induction y using induction_on with
        | zero => simp
        | add a b ha hb => simp [mul_add, map_add, ha, hb]
        | neg a ha => simp [mul_neg, map_neg, ha]
        | cls Y' =>
          rw [cls_mul_cls, fibreAdd, lift_cls, lift_cls, lift_cls, cls_mul_cls]
          exact cls_iso _ _ (RelVar.fibreProdIso Y.1 Y'.1 p.1) }

theorem fibre_cls (p : D.carrier) (Y : Adm D e) : fibre p (cls Y) = cls (Y.fibre p.1) := by
  change fibreAdd p.1 (cls Y) = cls (Y.fibre p.1)
  unfold fibreAdd
  exact lift_cls _ _ Y

theorem fibre_L (p : D.carrier) : fibre p (L D e) = L _ e := by
  have htimes (Y : Adm D e) : fibre p (cls Y.timesLine0) = L _ e * fibre p (cls Y) := by
    rw [fibre_cls, fibre_cls]
    rw [cls_iso _ (Y.fibre p.1).timesLine0 (RelVar.fibreTimesLine0Iso Y.1 p.1)]
    exact (L_mul_cls_adm (Y.fibre p.1)).symm
  change fibre p (∑ i : D.partition.index, cls (D.pieceAdm e i).timesLine0) = L _ e
  rw [map_sum]
  simp_rw [htimes]
  rw [← Finset.mul_sum, ← map_sum]
  change L _ e * fibre p 1 = L _ e
  rw [map_one, mul_one]

/-- The fibre at a point outside `D` vanishes. -/
theorem fibreAdd_eq_zero (p : Aff k D.dim) (hp : p ∉ D.carrier) (x : K0 D e) :
    fibreAdd p x = 0 := by
  induction x using induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    change cls (Y.fibre p) = 0
    apply cls_empty
    apply RelVar.fibre_isEmpty_of_not_mem
    rintro ⟨y, hy⟩
    exact hp (hy ▸ Y.1.mem y)

/-! ### Push-forward -/

/-- The push-forward of an admissible generator. -/
def _root_.SpecializingHK.PaperIII.Section4.Adm.push (ρ : ConsSet.Hom D' D) (Y : Adm D' e) :
    Adm D e :=
  ⟨Y.1.push ρ, Y.2⟩

/-- The **push-forward** `ρ_!` along a morphism of constructible sets. -/
def push (ρ : ConsSet.Hom D' D) : K0 D' e →+ K0 D e :=
  lift (fun Y => cls (Y.push ρ)) (by
    intro r hr
    cases hr with
    | iso Y Y' f =>
      rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, sub_eq_zero]
      exact cls_iso _ _
        { iso := f.iso
          over := by
            change f.iso.hom ≫ (Y'.1.map ≫ ρ.hom) = Y.1.map ≫ ρ.hom
            rw [← Category.assoc, f.over]
          phase := f.phase }
    | empty Y h =>
      rw [FreeAbelianGroup.lift_apply_of]
      exact cls_empty _ h
    | scissor X Y Z c =>
      rw [map_sub, map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of, sub_sub, sub_eq_zero]
      exact cls_scissor _ _ _
        { i :=
            { hom := c.i.hom
              over := by
                change c.i.hom ≫ (X.1.map ≫ ρ.hom) = Y.1.map ≫ ρ.hom
                rw [← Category.assoc, c.i.over]
              phase := c.i.phase }
          j :=
            { hom := c.j.hom
              over := by
                change c.j.hom ≫ (X.1.map ≫ ρ.hom) = Z.1.map ≫ ρ.hom
                rw [← Category.assoc, c.j.over]
              phase := c.j.phase }
          closed := c.closed
          open_ := c.open_
          compl := c.compl }
    | exp he Y =>
      rw [FreeAbelianGroup.lift_apply_of]
      have hiso : RelVar.Iso ((Y.1.timesLine).push ρ) ((Y.1.push ρ).timesLine) :=
        { iso := CategoryTheory.Iso.refl _
          over := by
            change 𝟙 _ ≫ (reducedPullbackFst Y.1.Y.str (affStr k 1) ≫ (Y.1.map ≫ ρ.hom)) =
              (reducedPullbackFst Y.1.Y.str (affStr k 1) ≫ Y.1.map) ≫ ρ.hom
            rw [Category.id_comp, Category.assoc]
          phase := by simp [RelVar.push, RelVar.timesLine] }
      rw [cls_iso _ ⟨(Y.1.push ρ).timesLine, Or.inl he⟩ hiso]
      exact cls_timesLine he (Y.push ρ))

theorem push_cls (ρ : ConsSet.Hom D' D) (Y : Adm D' e) : push ρ (cls Y) = cls (Y.push ρ) :=
  lift_cls _ _ Y

/-- `ρ_!` commutes with multiplication by `𝕃`. -/
theorem push_L_mul (ρ : ConsSet.Hom D' D) (x : K0 D' e) : push ρ (L D' e * x) = L D e * push ρ x := by
  induction x using induction_on with
  | zero => simp
  | add a b ha hb => simp [mul_add, map_add, ha, hb]
  | neg a ha => simp [mul_neg, map_neg, ha]
  | cls Y =>
    rw [L_mul_cls_adm, push_cls, push_cls, L_mul_cls_adm]
    apply cls_iso
    exact
      { iso := CategoryTheory.Iso.refl _
        over := by
          change 𝟙 _ ≫ (reducedPullbackFst Y.1.Y.str (affStr k 1) ≫ (Y.1.map ≫ ρ.hom)) =
            (reducedPullbackFst Y.1.Y.str (affStr k 1) ≫ Y.1.map) ≫ ρ.hom
          rw [Category.id_comp, Category.assoc]
        phase := by
          simp only [CategoryTheory.Iso.refl_hom, Scheme.Hom.id_appTop]
          rfl }

/-- The identity morphism of a constructible set. -/
def _root_.SpecializingHK.PaperIII.Section4.ConsSet.Hom.id (D : ConsSet k) : ConsSet.Hom D D where
  hom := 𝟙 _
  over := Category.id_comp _
  mapsTo := fun _ h => h

/-- Composition of morphisms of constructible sets. -/
def _root_.SpecializingHK.PaperIII.Section4.ConsSet.Hom.comp {D'' : ConsSet k}
    (σ : ConsSet.Hom D'' D') (ρ : ConsSet.Hom D' D) : ConsSet.Hom D'' D where
  hom := σ.hom ≫ ρ.hom
  over := by rw [Category.assoc, ρ.over, σ.over]
  mapsTo := fun x hx => ρ.mapsTo _ (σ.mapsTo x hx)

theorem push_comp {D'' : ConsSet k} (σ : ConsSet.Hom D'' D') (ρ : ConsSet.Hom D' D) (x : K0 D'' e) :
    push (σ.comp ρ) x = push ρ (push σ x) := by
  induction x using induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    rw [push_cls, push_cls, push_cls]
    apply cls_iso
    exact
      { iso := CategoryTheory.Iso.refl _
        over := by
          change 𝟙 _ ≫ ((Y.1.map ≫ σ.hom) ≫ ρ.hom) = Y.1.map ≫ (σ.hom ≫ ρ.hom)
          rw [Category.id_comp, Category.assoc]
        phase := by
          simp only [CategoryTheory.Iso.refl_hom, Scheme.Hom.id_appTop]
          rfl }

/-- The morphism from a constructible set to the point `Spec k`. -/
def _root_.SpecializingHK.PaperIII.Section4.ConsSet.toPt (D : ConsSet k) :
    ConsSet.Hom D (ConsSet.pt k) where
  hom := affStr k D.dim ≫ inv (affStr k 0)
  over := by simp only [ConsSet.pt, ConsSet.univ, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  mapsTo := fun _ _ => Set.mem_univ _

/-- `π_!`, the push-forward to the point, which forgets the map to `D`. -/
def pi (D : ConsSet k) : K0 D e →+ K0 (ConsSet.pt k) e := push D.toPt

/-- The **class of a constructible set over `D`**: `[D' → D] = ρ_!(1_{D'})`. For `D = pt` this is
the class `[D'] ∈ K_0(Var_k)` of a constructible subset of `𝔸^m_k` (Lemma 4.1 (1)). -/
def consClass (ρ : ConsSet.Hom D' D) : K0 D e := push ρ 1

/-- The class of a constructible set is the sum of the classes of the pieces of any partition into
locally closed subsets contained in it. -/
theorem one_eq_partition (P : D.Partition) (hsub : ∀ i, P.piece i ⊆ D.carrier) :
    (1 : K0 D e) = ∑ i, cls (⟨D.pieceVar (P.piece i) (P.locallyClosed i) (hsub i), Or.inr rfl⟩ :
      Adm D e) :=
  one_eq_partition_of_contained P hsub

/-! ### Fibres of push-forwards -/

/-- `ρ_!` is compatible with fibres: the fibre of `ρ_! x` at `p ∈ D` is the push-forward to the
point of the fibre of `x` over `p` (the varieties over `D'` restricted to the fibre `ρ⁻¹(p)`), which
is computed as the fibre of `x` viewed over `D` through `ρ`. Stated as: for a generator, the fibre of
`ρ_![Y]` at `p` is the class over `κ(p)` of `(Y ×_{𝔸^m} Spec κ(p))_red` for the map `Y → D' → D`. -/
theorem fibre_push (ρ : ConsSet.Hom D' D) (p : D.carrier) (Y : Adm D' e) :
    fibre p (push ρ (cls Y)) = cls ((Y.push ρ).fibre p.1) := by
  rw [push_cls, fibre_cls]

/-! ### Pull-back -/

/-- The **pull-back** `ρ^*` along a morphism of constructible sets, a ring homomorphism. -/
def pull (ρ : ConsSet.Hom D' D) : K0 D e →+* K0 D' e :=
  { pullAdd ρ with
    map_one' := pullAdd_one ρ
    map_mul' := pullAdd_mul ρ }

theorem pull_L (ρ : ConsSet.Hom D' D) : pull ρ (L D e) = L D' e :=
  pullAdd_L ρ

theorem pull_comp {D'' : ConsSet k} (σ : ConsSet.Hom D'' D') (ρ : ConsSet.Hom D' D) (x : K0 D e) :
    pull (σ.comp ρ) x = pull σ (pull ρ x) :=
  pullAdd_comp_aux σ ρ (σ.comp ρ) rfl x

theorem pull_id (x : K0 D e) : pull (ConsSet.Hom.id D) x = x :=
  pullAdd_id_aux (ConsSet.Hom.id D) rfl x

/-! ### The involution `*` -/

/-- The involution `[Y → D, g]^* = [Y → D, -g]` of `K_0^exp(Var_D)`; it fixes the classes with
phase `0`, in particular the powers of `𝕃`. -/
def star (D : ConsSet k) : K0ExpVar D →+* K0ExpVar D :=
  { starAdd D with
    map_one' := starAdd_one D
    map_mul' := starAdd_mul D }

theorem star_cls (D : ConsSet k) (Y : RelVar D) :
    star D (cls Y.admExp) = cls ({ Y with phase := -Y.phase } : RelVar D).admExp :=
  starAdd_cls D Y.admExp

theorem star_star (D : ConsSet k) (x : K0ExpVar D) : star D (star D x) = x := by
  induction x using induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    change star D (star D (cls Y.1.admExp)) = cls Y.1.admExp
    rw [star_cls, star_cls]
    apply cls_iso
    exact
      { iso := CategoryTheory.Iso.refl _
        over := Category.id_comp _
        phase := by
          simp only [CategoryTheory.Iso.refl_hom, Scheme.Hom.id_appTop]
          exact (neg_neg Y.1.phase).symm }

theorem star_toExp (D : ConsSet k) (x : K0Var D) : star D (toExp D x) = toExp D x := by
  induction x using induction_on with
  | zero => simp
  | add a b ha hb => simp [map_add, ha, hb]
  | neg a ha => simp [map_neg, ha]
  | cls Y =>
    rw [toExp_cls]
    change star D (cls Y.1.admExp) = cls Y.1.admExp
    rw [star_cls]
    apply cls_iso
    have h0 : Y.1.phase = 0 := Y.2.resolve_left (by decide)
    exact
      { iso := CategoryTheory.Iso.refl _
        over := Category.id_comp _
        phase := by
          simp only [CategoryTheory.Iso.refl_hom, Scheme.Hom.id_appTop]
          change Y.1.phase = -Y.1.phase
          simp [h0] }

theorem star_L (D : ConsSet k) : star D (L D true) = L D true := by
  rw [← toExp_L, star_toExp]

end K0

end SpecializingHK.PaperIII.Section4
