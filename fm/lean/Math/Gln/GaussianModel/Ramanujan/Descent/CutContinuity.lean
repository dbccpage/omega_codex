import Gln.GaussianModel.Ramanujan.Descent.DiagramMassCost
import Gln.GaussianModel.Ramanujan.Module.Defs

noncomputable section

namespace RamanujanBound.Descent

open CategoryTheory Limits Real Set Slicing Axes
open scoped ENNReal

section

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] (σ : Stability D) {A B A' B' : D} {θ a : ℝ}

theorem exists_low (f : A ⟶ B) (a : ℝ) : ∃ (C : D) (g : A ⟶ C), σ.mass (cone g) = σ.mass (σ.lo a (cone f)) ∧
    ∀ θ ≤ a, σ.mass (cone (σ.loMap θ f)) = σ.mass (cone (σ.loMap θ g)) := by
  obtain ⟨C, h, t⟩ := IsTri.cocone (toCone f ≫ σ.hiπ a _)
  obtain ⟨g, _, u, e, -⟩ := (tri_cone f).octahedral_cocone (σ.isTri a _) t
  refine ⟨C, g, σ.mass_iso u.coneIso, fun θ l => ?_⟩
  have := isIso_loMap t ((σ.above_hi a _).mono l)
  exact σ.mass_iso (coneCongr (.refl _) (asIso (σ.loMap θ h)) (by simp [← loMap_comp, e]))

theorem exists_low_cut {ι : Type*} [Fintype ι] {A B : ι → D} (f : ∀ i, A i ⟶ B i) {η : ι → ℝ} (p : ∀ i, 0 < η i)
    (h : ∀ i, σ.mass (σ.lo (3 / 4) (cone (f i))) ≤ η i) :
    ∃ t ∈ Icc (2 / 5 : ℝ) (3 / 5), ∀ i, σ.mass (cone (σ.loMap t (f i))) ≤ (30 * Fintype.card ι + 1) * η i := by
  choose C g m e using fun i => exists_low σ (f i) (3 / 4)
  obtain ⟨t, ⟨l₁, l₂⟩, l⟩ := exists_grid σ g (fun i => (inv_pos.2 (p i)).le) (w := 1 / 5) (by simp) (2 / 5) 1
  norm_num at l
  refine ⟨t, ⟨l₁.le, by linarith⟩, fun i => ?_⟩
  have s : ∑ i, (η i)⁻¹ * σ.mass (cone (g i)) ≤ Fintype.card ι :=
    (Finset.sum_le_sum fun i _ => (inv_mul_le_one₀ (p i)).2 ((m i).trans_le (h i))).trans (by simp)
  have d := (Finset.single_le_sum (fun i _ => mul_nonneg (inv_pos.2 (p i)).le (defect_nonneg σ t (g i))) (Finset.mem_univ i)).trans
    (l.trans (mul_le_mul_of_nonneg_left s (by simp)))
  rw [inv_mul_le_iff₀ (p i)] at d
  linarith [e i t (by linarith), mass_cone_lo σ t (g i), σ.mass_lo_le (t - π) (cone (g i)), m i, h i]

theorem mass_lo_third {C : D} (t : IsExt A B C) (h : σ.above a A) (l : θ + π / 3 ≤ a) : σ.mass (σ.lo θ B) ≤ 4 * σ.mass (σ.lo a C) := by
  have := σ.mass_lo_ext t (w := π / 3) ⟨by angles, by angles⟩ l
  rw [cos_pi_div_three, σ.isNorm.zero (isZero_lo.2 h)] at this; linarith

theorem mass_lo_square {f : A ⟶ B} {f' : A' ⟶ B'} {u : A ⟶ A'} {v : B ⟶ B'} (e : f ≫ v = u ≫ f') (hu : σ.above a (cone u))
    (hv : σ.above a (cone v)) : σ.mass (σ.lo (a - π / 3) (cone f)) ≤ 4 * σ.mass (cone f') := by
  rw [← σ.mass_iso ((ext_comp e).hi_of_above (θ := a - π / 3) hv.mono).2.some]
  linarith [mass_lo_third σ (θ := a - π / 3) (ext_comp (g := f') rfl) hu (by simp), σ.mass_lo_le a (cone f')]

variable [Sized D] {σ : Slicing (FinPart D)} {A B : FinPart D} {X : D}

def coneObj (f : A ⟶ B) : cone f.hom ≅ (cone f).obj := (FinPart.isTri_iff.1 (tri_cone f)).coneIso

theorem upper_lift {i : A.obj ⟶ X} (h : σ.Upper θ (cone i)) (b : σ.below θ B) (u : B.obj ⟶ X) : ∃ v : B ⟶ A, v.hom ≫ i = u :=
  have ⟨v, e⟩ := (tri_cone i).lift u (h _ b _); ⟨⟨v⟩, e⟩

theorem upper_ext {i : A.obj ⟶ X} (h : σ.Upper θ (cone i)) (b : σ.below θ B) {u v : B ⟶ A} (e : u.hom ≫ i = v.hom ≫ i) : u = v :=
  ObjectProperty.hom_ext _ ((tri_cone i).cancel_left (h.shift (θ := θ) (-1) (by angles) _ b) e)

theorem above_cone {i : B.obj ⟶ X} {j : A.obj ⟶ X} {u : A ⟶ B} (e : u.hom ≫ i = j) (hi : σ.Upper θ (cone i)) (hj : σ.Upper θ (cone j)) :
    σ.above θ (cone u) := upper_obj.1 (((ext_comp e).upper₁ hj hi).of_iso (coneObj u))

end

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜]
  {r : ℕ} [NeZero r] {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] {s : Scale r} {σ : Stability (𝔸.Mod R)} {X Y : 𝔸.Large R} {η : ℝ}

structure Tame (s : Scale r) (X : 𝔸.Large R) : Prop where
  neg : X.hsum s (Iio 0) = 0
  fin : X.hsum s {0} ≠ ∞

def Near (s : Scale r) (f : X ⟶ Y) (η : ℝ) : Prop :=
  ∀ n ∈ Icc s.b₀ s.b₁, X.hl (n • 𝔸.h) 0 + Y.hl (n • 𝔸.h) 0 ≤ 2 * Large.hrank f (n • 𝔸.h) 0 + .ofReal η

structure Low (s : Scale r) (σ : Stability (𝔸.Mod R)) (X : 𝔸.Large R) extends Tame s X where
  A : 𝔸.Mod R
  i : A.obj ⟶ X
  below : σ.below 3 A
  upper : σ.Upper 3 (cone i)
  lines : (s.lines R).Upper (3 - s.ε / 8) ((𝔸.U R).obj (cone i))
  size : ‖A‖ ≤ s.C * (X.hsum s {0}).toReal

theorem Tame.nonempty_low (t : Tame s X) (h : Standard s σ) : Nonempty (Low s σ X) :=
  have ⟨A, _, ⟨i, _, e⟩, b, u, l, _, n⟩ := h.exists_cut t.neg t.fin le_rfl
  ⟨t, A, i, b, u.of_iso e.coneIso.symm, l.of_iso ((𝔸.U R).mapIso e.coneIso.symm), n⟩

def Low.map (a : Low s σ X) (b : Low s σ Y) (f : X ⟶ Y) : a.A ⟶ b.A := (upper_lift b.upper a.below (a.i ≫ f)).choose

@[reassoc (attr := simp)] theorem Low.map_i (a : Low s σ X) (b : Low s σ Y) (f : X ⟶ Y) : (a.map b f).hom ≫ b.i = a.i ≫ f :=
  (upper_lift b.upper a.below (a.i ≫ f)).choose_spec

abbrev lowDiagram {J : Type*} [Category J] (X : J ⥤ 𝔸.Large R) (a : ∀ j, Low s σ (X.obj j)) : J ⥤ 𝔸.Mod R where
  obj j := (a j).A
  map f := (a _).map (a _) (X.map f)
  map_id j := upper_ext (a j).upper (a j).below (by simp)
  map_comp _ _ := upper_ext (a _).upper (a _).below (by simp)

theorem Low.mass_lo_le (h : Standard s σ) (a : Low s σ X) (b : Low s σ Y) {f : X ⟶ Y} (p : 0 ≤ η) (n : Near s f η) :
    σ.mass (σ.lo (3 / 4) (cone (a.map b f))) ≤ 16 * s.C ^ 5 * η := by
  have := s.pos; have := s.le; have := s.one_le_C; have := pi_gt_d2; have := pi_lt_d2
  obtain ⟨L, L', V, V', i, _, i', _, u, t, t', v, v', e, small⟩ := exists_truncation s f a.neg b.neg a.fin b.fin p n
  replace v := v.of_iso t.coneIso.symm
  replace v' := v'.of_iso t'.coneIso.symm
  let U := FinPart.map (𝔸.U R)
  obtain ⟨k, ek⟩ := upper_lift v (h.turns_U.below a.below).mono ((𝔸.U R).map a.i)
  obtain ⟨k', ek'⟩ := upper_lift v' (h.turns_U.below b.below).mono ((𝔸.U R).map b.i)
  have sq : U.map (a.map b f) ≫ k' = k ≫ u := upper_ext v' (h.turns_U.below a.below).mono (by
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom, Category.assoc, Category.assoc, e, ek', reassoc_of% ek]
    exact ((𝔸.U R).map_comp ..).symm.trans (((𝔸.U R).congr_map (a.map_i b f)).trans ((𝔸.U R).map_comp ..)))
  have m₁ := mass_lo_square (s.lines R) sq (above_cone ek v.mono (a.lines.of_iso (coneMap ..).symm))
    (above_cone ek' v'.mono (b.lines.of_iso (coneMap ..).symm))
  let K := σ.lo (3 / 4) (cone (a.map b f))
  have m₂ := mass_lo_third (s.lines R) (θ := 3 / 4 + s.ε / 8) (a := 3 - s.ε / 8 - π / 3)
    (((σ.isExt (3 / 4) (cone (a.map b f))).map U).inv.iso₃ (coneMap ..).symm) ((h.turns_U.above (σ.above_hi ..)).shift _) (by linarith)
  rw [(s.lines R).mass_iso (h.turns_U.below (σ.below_lo ..)).loIso] at m₂
  have m₃ := (s.mass_lines_le _).trans (mul_le_mul_of_nonneg_left ((FinPart.isNorm.coneLE_iff (tri_cone u)).1 small) (by linarith))
  have m₄ : ‖K‖ ≤ s.C * ‖U.obj K‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by linarith) (FinPart.norm_nonneg _)), ENNReal.ofReal_mul (by linarith),
      FinPart.ofReal_norm, FinPart.ofReal_norm]
    exact esize_le_U s K.obj
  calc _ ≤ s.C * ‖K‖ := h.mass_le K
    _ ≤ s.C * (s.C * (s.C * (s.lines R).mass (U.obj K))) := by grw [m₄, s.norm_le_mass_lines]
    _ ≤ s.C * (s.C * (s.C * (16 * (s.C * (s.C * η))))) := by gcongr; linarith
    _ = _ := by ring

end RamanujanBound.Descent
