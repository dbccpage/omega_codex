import Gln.GaussianModel.FormsAsCovers.RankModules.Heart.Defs

noncomputable section
namespace FormsAsCovers.Labels
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing FormsAsCovers.Shear

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D]

variable (D) in
structure Perfect (r : ℕ) where
  T : ℝ → D ⥤ D
  [commShift : ∀ a, (T a).CommShift ℤ]
  [triangulated : ∀ a, (T a).IsTriangulated]
  [equivalence : ∀ a, (T a).IsEquivalence]
  unit : T 0 ≅ 𝟭 D
  add (E : D) {a b c : ℝ} : a + b = c → ((T b).obj ((T a).obj E) ≅ (T c).obj E)
  sec (a b : ℝ) : AddSubgroup (T a ⟶ T b)
  id_mem (a) : 𝟙 _ ∈ sec a a
  comp_mem {a b c s t} : s ∈ sec a b → t ∈ sec b c → s ≫ t ∈ sec a c
  divisible {n : ℤ} : n ≠ 0 → ∀ E : D, IsIso (n • 𝟙 E)
  sections {a b : ℝ} : a ≤ b → ∃ (s : Fin (r + 1) → (T a ⟶ T b)) (Z : Fin (r + 1) → D → Prop), (∀ i, s i ∈ sec a b) ∧
    (∀ E, (∀ i, Z i E) → IsZero E) ∧ ∀ i E N,
      ((∃ p : E ⟶ N, IsTri ((s i).app E) ((T b).map p)) ∨ ∃ k : N ⟶ E, IsTri ((T a).map k) ((s i).app E)) → Z i N ∧ ∀ j, Z j E → Z j N

attribute [instance] Perfect.commShift Perfect.triangulated Perfect.equivalence

namespace Perfect
variable {r : ℕ} (P : Perfect D r) {σ : Stability D} {a b η θ w : ℝ} {E : D}

theorem gen_step (σ : Stability D) (p : 0 ≤ η) (e : a + η = b) : ∃ s : Fin (r + 1) → (P.T a ⟶ P.T b), (∀ i, s i ∈ P.sec a b) ∧
    ∀ {θ E Q} (q : (P.T b).obj E ⟶ Q), (∀ j : ℕ, σ.below (θ + (j + 1) * π) ((P.T (a - (j + 1) * η)).obj E)) → σ.above θ Q →
      (∀ i, (s i).app E ≫ q = 0) → q = 0 := by
  obtain ⟨s, Z, mem, zero, cone⟩ := P.sections (show a ≤ b by linarith)
  refine ⟨s, mem, fun {θ E Q} q low hi kills => ?_⟩
  obtain ⟨F, z⟩ : ∃ F : Finset (Fin (r + 1)), ∀ i ∉ F, Z i E := ⟨.univ, by simp⟩
  induction F using Finset.induction generalizing E with
  | empty => exact ((P.T b).map_isZero (zero E (by simpa using z))).eq_of_src ..
  | insert i F _ ih =>
    obtain ⟨N, p, t⟩ : ∃ (N : D) (p : E ⟶ N), IsTri ((s i).app E) ((P.T b).map p) := by
      obtain ⟨C, c, t⟩ := IsTri.cone ((s i).app E)
      exact ⟨_, (P.T b).preimage (c ≫ ((P.T b).objObjPreimageIso C).inv), by simpa using t.comp_iso _⟩
    obtain ⟨q, rfl⟩ := t.desc q (kills i)
    have c := cone i E N (.inl ⟨p, t⟩)
    rw [ih q (fun j => ?_) (fun j => ?_) (by grind), comp_zero]
    · exact ((t.isExt.map (P.T (-((j + 2) * η)))).of_iso (P.add E (by push_cast; ring)) (P.add E (by linarith)) (P.add N (by linarith))).below₃
        (low (j + 1)) (low j)
    · obtain ⟨C, c, u⟩ := IsTri.cone p
      obtain ⟨_, v⟩ := t.rot
      obtain ⟨iso, -⟩ := v.cone_unique (u.map (P.T b))
      obtain ⟨f, k⟩ := (u.map (P.T a)).desc ((s j).app N ≫ q) (by simpa using kills j)
      have l : σ.below θ ((P.T a).obj C) := (((low 0).of_iso (P.add E (a := a) (b := -η) (by simp; ring)).symm).shift 1).of_iso <|
        (((P.T (-η)).commShiftIso (1 : ℤ)).app _).symm ≪≫ (P.T (-η)).mapIso iso ≪≫ P.add C (by linarith)
      rw [← k, l.perp hi le_rfl f, comp_zero]

theorem cogen_step (σ : Stability D) (p : 0 ≤ η) (e : a + η = b) : ∃ s : Fin (r + 1) → (P.T a ⟶ P.T b), (∀ i, s i ∈ P.sec a b) ∧
    ∀ {θ E Y} (y : Y ⟶ (P.T a).obj E), (∀ j : ℕ, σ.above (θ - (j + 1) * π) ((P.T (b + (j + 1) * η)).obj E)) → σ.below θ Y →
      (∀ i, y ≫ (s i).app E = 0) → y = 0 := by
  obtain ⟨s, Z, mem, zero, cone⟩ := P.sections (show a ≤ b by linarith)
  refine ⟨s, mem, fun {θ E Y} y hi low kills => ?_⟩
  obtain ⟨F, z⟩ : ∃ F : Finset (Fin (r + 1)), ∀ i ∉ F, Z i E := ⟨.univ, by simp⟩
  induction F using Finset.induction generalizing E with
  | empty => exact ((P.T a).map_isZero (zero E (by simpa using z))).eq_of_tgt ..
  | insert i F _ ih =>
    obtain ⟨N, k, t⟩ : ∃ (N : D) (k : N ⟶ E), IsTri ((P.T a).map k) ((s i).app E) := by
      obtain ⟨C, c, t⟩ := IsTri.cocone ((s i).app E)
      exact ⟨_, (P.T a).preimage (((P.T a).objObjPreimageIso C).hom ≫ c), by simpa using t.iso_comp _⟩
    obtain ⟨y, rfl⟩ := t.lift y (kills i)
    have c := cone i E N (.inr ⟨k, t⟩)
    rw [ih y (fun j => ?_) (fun j => ?_) (by grind), zero_comp]
    · exact ((t.isExt.map (P.T ((j + 2) * η))).of_iso (P.add N (by linarith)) (P.add E (by linarith)) (P.add E (by push_cast; ring))).above₁
        (hi j) (hi (j + 1))
    · obtain ⟨C, c, u⟩ := IsTri.cocone k
      obtain ⟨_, v⟩ := t.inv
      obtain ⟨iso, -⟩ := v.cocone_unique (u.map (P.T a))
      obtain ⟨f, k⟩ := (u.map (P.T b)).lift (y ≫ (s j).app N) (by simpa using kills j)
      have l : σ.above θ ((P.T b).obj C) := (((hi 0).of_iso (P.add E (a := b) (b := η) (by simp)).symm).shift (-1)).of_iso <|
        (((P.T η).commShiftIso (-1 : ℤ)).app _).symm ≪≫ (P.T η).mapIso iso ≪≫ P.add C e
      rw [← k, low.perp l le_rfl f, zero_comp]

variable (σ) in
def Positive : Prop := ∀ ⦃a θ E⦄, 0 ≤ a → σ.below θ E → σ.below θ ((P.T a).obj E)

variable {P}

theorem lowers_of_raises (h : σ.Raises σ.toSlicing (P.T a).obj w) (e : a + b = 0) : σ.Lowers σ.toSlicing (P.T b).obj w := fun _ _ k =>
  σ.above_iff.2 fun N l => ((Perp.map_iff (P.T b)).2 ((h l).perp k)).of_iso (P.add N e ≪≫ P.unit.app N) (.refl _)

namespace Positive
variable (pos : P.Positive σ) (slow : σ.Raises σ.toSlicing (P.T (-η)).obj w)
include pos

theorem above (h : σ.above θ ((P.T b).obj E)) (l : a ≤ b) : σ.above θ ((P.T a).obj E) :=
  (lowers_of_raises (w := 0) (b := a - b) (fun _ _ k => (pos (sub_nonneg.2 l) k).mono) (by ring) h).of_iso (P.add E (by ring)) |>.mono

include slow

theorem raises (n : ℕ) (l : -(n * η) ≤ a) : σ.Raises σ.toSlicing (P.T a).obj (n * w) := by
  induction n generalizing a with
  | zero => exact fun _ _ k => (pos (by simpa using l) k).mono
  | succ n ih => push_cast at l; exact (((ih (a := a + η) (by linarith)).comp slow).of_iso fun E => P.add E (by ring)).mono

theorem gen (p : 0 ≤ η) (l : w ≤ π) (n : ℕ) (h : 0 ≤ a) (e : a + n * η = b) : ∃ s : Fin ((r + 1) ^ n) → (P.T a ⟶ P.T b), (∀ i, s i ∈ P.sec a b) ∧
    ∀ {E Q} (q : (P.T b).obj E ⟶ Q), σ.below (π / 2 - w) E → σ.above (-(π / 2)) Q → (∀ i, (s i).app E ≫ q = 0) → q = 0 := by
  induction n generalizing b with
  | zero =>
    obtain rfl : a = b := by simpa using e
    exact ⟨fun _ => 𝟙 _, fun _ => P.id_mem a, fun q _ _ k => by simpa using k 0⟩
  | succ n ih =>
    obtain ⟨s, m, k⟩ := ih rfl
    obtain ⟨t, m', k'⟩ := P.gen_step σ p (a := a + n * η) (b := b) (by push_cast at e; linarith)
    refine ⟨fun i => s (finProdFinEquiv.symm i).1 ≫ t (finProdFinEquiv.symm i).2, fun _ => P.comp_mem (m _) (m' _), fun q lo hi z =>
      k' q (fun j => ?_) hi fun j => k _ lo hi fun i => ?_⟩
    · refine (pos.raises slow (j + 1) ?_ lo).mono ?_ <;> push_cast <;> nlinarith [n.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)]
    · have := z (finProdFinEquiv (i, j)); beta_reduce at this; erw [Equiv.symm_apply_apply] at this; simpa using this

theorem exists_cogenerating_sections (p : 0 ≤ η) (l : w ≤ π) (n : ℕ) (e : a + n * η = b) : ∃ s : Fin ((r + 1) ^ n) → (P.T a ⟶ P.T b), (∀ i, s i ∈ P.sec a b) ∧
    ∀ {E Y} (y : Y ⟶ (P.T a).obj E), σ.above (-(π / 2) + w) ((P.T b).obj E) → σ.below (π / 2) Y → (∀ i, y ≫ (s i).app E = 0) → y = 0 := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = b := by simpa using e
    exact ⟨fun _ => 𝟙 _, fun _ => P.id_mem a, fun q _ _ k => by simpa using k 0⟩
  | succ n ih =>
    push_cast at e
    obtain ⟨s, m, k⟩ := ih (a := a + η) (by linarith)
    obtain ⟨t, m', k'⟩ := P.cogen_step σ p (a := a) rfl
    refine ⟨fun i => t (finProdFinEquiv.symm i).2 ≫ s (finProdFinEquiv.symm i).1, fun _ => P.comp_mem (m' _) (m _), fun {E _} y hi lo z =>
      k' y (fun j => ?_) lo fun j => k _ hi lo fun i => ?_⟩
    · refine (pos.above ((lowers_of_raises (pos.raises slow (j + 1) le_rfl) (neg_add_cancel _) hi).of_iso (P.add E rfl)) ?_).mono ?_ <;>
        push_cast <;> nlinarith [n.cast_nonneg (α := ℝ), j.cast_nonneg (α := ℝ)]
    · have := z (finProdFinEquiv (i, j)); beta_reduce at this; erw [Equiv.symm_apply_apply] at this; simpa using this

end Positive

variable (P σ) in
structure Fits (β : ℝ) (steps : ℝ → ℕ) : Prop where
  positive : P.Positive σ
  small : β ∈ Ioc 0 (1 / 2)
  mild : σ.Raises σ.toSlicing (P.T (-1)).obj 1
  slow {w : ℝ} : 0 < w → 0 < steps w ∧ σ.Raises σ.toSlicing (P.T (-(steps w : ℝ)⁻¹)).obj w
  mass {a : ℝ} : a ∈ Icc 0 1 → ∀ E, β * σ.mass ((P.T a).obj E) ≤ σ.mass E
  steep : Steep σ (fun E => Shear.rank σ ((P.T 1).obj E)) β

@[simps T first last sec] def Fits.twists {β steps} (h : P.Fits σ β steps) {J : Type} (d : J → ℝ) (mem : ∀ a, d a ∈ Icc 0 1) {first last : J}
    (zero : d first = 0) (one : d last = 1) : Twists σ J β fun w => (r + 1) ^ steps (min w 1) :=
  have slow {w a : ℝ} (p : 0 < w) (l : a ≤ 1) : σ.Raises σ.toSlicing (P.T (-(a / steps w))).obj w :=
    (h.positive.raises (h.slow p).2 1 (by grw [l]; simp)).mono
  have le (w : ℝ) : min w 1 ≤ π := by linarith [min_le_right w 1, two_le_pi]
  { T a := P.T (d a)
    first := first
    last := last
    unit := eqToIso (congrArg P.T zero) ≪≫ P.unit
    sec _ _ := P.sec _ _
    divisible := P.divisible
    small := h.small
    below_twist a _ _ k := h.positive (mem a).1 k
    above_of_last a _ _ k := h.positive.above k (one ▸ (mem a).2)
    above_last k := lowers_of_raises h.mild (by simp [one]) k
    mass_twist a := h.mass (mem a)
    steep := one ▸ h.steep
    gen a w p := by
      have p := lt_min p one_pos
      have := (h.slow p).1; have := (mem a).1
      obtain ⟨s, m, k⟩ := h.positive.gen (b := d a) (slow p (mem a).2) (by positivity) (le w) (steps (min w 1)) zero.ge (by rw [zero]; field_simp; ring)
      exact ⟨s, m, fun q b => k q (b.mono (by linarith [min_le_left w 1]))⟩
    cogen a w p := by
      have p := lt_min p one_pos
      have := (h.slow p).1; have := sub_nonneg.2 (mem a).2
      obtain ⟨s, m, k⟩ := h.positive.exists_cogenerating_sections (a := d a) (b := d last) (slow p (sub_le_self 1 (mem a).1)) (by positivity) (le w) (steps (min w 1))
        (by rw [one]; field_simp; ring)
      exact ⟨s, m, fun y b => k y (b.mono (by linarith [min_le_left w 1]))⟩ }

end Perfect
end FormsAsCovers.Labels
