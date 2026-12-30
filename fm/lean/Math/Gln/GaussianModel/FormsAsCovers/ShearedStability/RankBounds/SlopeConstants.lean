import Gln.GaussianModel.FormsAsCovers.ShearedStability.RankBounds.SubobjectBounds

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent ZeroObject

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ : Stability D} {δ : D → ℝ} {A B E F G K : D} {a b c β s C κ : ℝ}

structure IsSlope (σ : Stability D) (δ : D → ℝ) (β C : ℝ) : Prop extends IsTest σ δ C where
  steep : Steep σ δ β
  pos : 0 < β
  le_one : β ≤ 1
  one_le : 1 ≤ C
  ceil (E : D) : Ceil σ δ (C * σ.mass E) E
  floor (E : D) : Floor σ δ (C * σ.mass E) E
  top {K F G : D} {c : ℝ} : IsExt K F G → σ.below (π / 2) G → Ceil σ δ c F → β * σ.mass (σ.hi (π / 2) F) ≤ c + C * σ.mass K

def slopeBound (a β : ℝ) : ℝ := 1 + a + 2 * a / β + (a + 1) * (2 / (1 - cos β))

theorem Steep.isSlope (h : Steep σ δ β) (t : IsTest σ δ a) (p : 0 ≤ a) (l : β ∈ Ioc 0 1) : IsSlope σ δ β (slopeBound a β) := by
  have := l.1; have := l.2; have := pi_gt_three
  have o : 0 < 1 - cos β := by simpa using cos_lt_cos_of_nonneg_of_le_pi le_rfl (by linarith) l.1
  have : 0 ≤ 2 * a / β := by positivity
  have : 0 ≤ (a + 1) * (2 / (1 - cos β)) := by positivity
  have le {x} (E : D) (h : x ≤ 1 + a + 2 * a / β + (a + 1) * (2 / (1 - cos β))) : x * σ.mass E ≤ slopeBound a β * σ.mass E :=
    mul_le_mul_of_nonneg_right h (by simp)
  refine ⟨t.mono (by unfold slopeBound; linarith), h, l.1, l.2, by unfold slopeBound; linarith,
    fun E => (h.ceil_mass t p l E).mono (le E (by linarith)), fun E => (h.floor_mass t p l E).mono (le E (by linarith)), fun {K F G c} x g k => ?_⟩
  have u := σ.cuts_hi (a := π / 2) (b := π / 2 + β) (by linarith) F
  have m : σ.mass (σ.hi (π / 2 + β) F) ≤ 2 / (1 - cos β) * σ.mass K := by
    rw [div_mul_eq_mul_div, le_div_iff₀ o]
    linarith [σ.mass_hi_ext (w := β) (a := π / 2) (b := π / 2 + β) x ⟨l.1.le, by linarith⟩, σ.mass_hi_eq_zero.2 g, σ.mass_hi_le (π / 2) K]
  rw [σ.mass_cuts u]
  linarith [k (.cut σ (π / 2) F), t.1 u.1, h (σ.between_slice (π / 2) (π / 2 + β) F).mono, t.ge (σ.hi (π / 2 + β) F),
    mul_le_mul_of_nonneg_left m (by linarith : 0 ≤ a + 1), mul_le_mul_of_nonneg_right l.2 (σ.mass_nonneg (σ.hi (π / 2 + β) F)),
    le (x := (a + 1) * (2 / (1 - cos β))) K (by linarith)]

def tilt (σ : Stability D) (δ : D → ℝ) (s : ℝ) (E : D) : ℝ := δ E - s * rank σ E

theorem Steep.isSlope_tilt (h : Steep σ δ (2 * β)) (t : IsTest σ δ a) (p : 0 ≤ a) (l : β ∈ Ioc 0 1) (k : |s| ≤ β) :
    IsSlope σ (Shear.tilt σ δ s) β (slopeBound (a + 1) β) :=
  Steep.isSlope (by simpa using! h.tilt (s := s) (by linarith)) ((t.sub ((isTest_rank σ).const_mul s)).mono (by linarith [l.2])) (by linarith) l

omit [IsTriangulated D] in
@[simp] theorem tilt_zero : tilt σ δ 0 = δ := funext fun _ => by simp [tilt]

namespace IsSlope
variable (h : IsSlope σ δ β C)
include h

omit [IsTriangulated D] in
theorem mul_le (l : a ≤ b) : C * a ≤ C * b := mul_le_mul_of_nonneg_left l (by linarith [h.one_le])

theorem ceil_lo (t : IsExt K F G) (g : σ.below (π / 2) G) (k : Ceil σ δ c F) : Ceil σ δ (c + C * σ.mass K) (σ.lo (π / 2) F) := by
  have u := σ.cuts (π / 2) F
  have := Ceil.ext h.additive (t.shift 1) (h.ceil _) (.of_below h.additive (g.shift 1)) ⟨u.1.shift 1, u.2.shift 1, u.3.shift 1⟩
  rw [h.additive.shift_one, σ.mass_shift] at this
  exact (((floor_lo h.additive).2 (k.floor h.additive)).ceil h.additive).mono (by linarith [h.additive u.1])

end IsSlope

theorem Ceil.of_tilt (h : Ceil σ (tilt σ δ s) c E) (p : 0 ≤ s) (e : σ.above (-(π / 2)) E) (l : rank σ E ≤ a) : Ceil σ δ (c + s * a) E :=
  fun A B t => by
    have : rank σ B ≤ a := by linarith [rank_additive σ t.1, heart_rank_nonneg (t.left e)]
    have k : δ B - s * rank σ B ≤ c := h t
    linear_combination k + s * this

theorem Floor.of_tilt (h : Floor σ (tilt σ δ s) b E) (p : 0 ≤ s) (e : σ.above (-(π / 2)) E) : Floor σ δ b E :=
  fun _ _ t => (h t).trans (sub_le_self _ (mul_nonneg p (heart_rank_nonneg (t.left e))))

end FormsAsCovers.Shear
