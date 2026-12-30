import Gln.GaussianModel.FormsAsCovers.ShearedStability.ShearedCentralCharge

noncomputable section
namespace FormsAsCovers.Shear
open CategoryTheory Limits Real Set RamanujanBound RamanujanBound.Slicing RamanujanBound.Descent

variable {D : Type*} [Category D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated D] [IsTriangulated D] {σ τ ρ : Stability D} {δ : D → ℝ} {a b a' b' c β ω : ℝ} {A B E : D}

theorem arctan_mem (a : ℝ) : -(π / 2) < arctan a ∧ arctan a < π / 2 := arctan_mem_Ioo a

namespace Slopes

theorem mono (h : Slopes σ δ a b E) (l : a' ≤ a) (l' : b ≤ b') : Slopes σ δ a' b' E :=
  ⟨h.1, fun t x y => (mul_le_mul_of_nonneg_right l (rank_nonneg x)).trans (h.sub t x y),
    fun t x y => (h.quot t x y).trans (mul_le_mul_of_nonneg_right l' (rank_nonneg y))⟩

theorem affine (h : Slopes σ δ a b E) (l : ℝ) (p : 0 < ω) : Slopes σ (fun E => (δ E - l * rank σ E) / ω) ((a - l) / ω) ((b - l) / ω) E :=
  ⟨h.1, fun t x y => by rw [div_mul_eq_mul_div, sub_mul]; grw [h.sub t x y], fun t x y => by rw [div_mul_eq_mul_div, sub_mul]; grw [h.quot t x y]⟩

theorem bounds (h : Slopes σ δ a b E) : a * rank σ E ≤ δ E ∧ δ E ≤ b * rank σ E :=
  have z := isZero_zero D
  ⟨h.sub (.id_zero E z) h.1 (.zero z), h.quot (.zero_id z E) (.zero z) h.1⟩

end Slopes

namespace IsShear
variable (h : IsShear σ τ δ)
include h

theorem proj_arctan (a : ℝ) (E : D) : τ.proj (arctan a + π / 2) E = cos (arctan a) * (δ E - a * rank σ E) := by
  rw [h.proj, cos_add_pi_div_two, sin_add_pi_div_two, sin_arctan, cos_arctan]; ring

theorem slopes (k : τ.Between (arctan a) (arctan b) E) : Slopes σ δ a b E := by
  obtain ⟨_, _⟩ := arctan_mem a; obtain ⟨_, _⟩ := arctan_mem b
  refine ⟨h.heart.1 k.mono, fun {A B} t x y => ?_, fun {A B} t x y => ?_⟩ <;> rw [← h.heart] at x y
  · have := τ.proj_nonneg (θ := arctan a + π / 2) (E := A) ⟨(t.above₁ k.1 y.1).mono, x.2.mono⟩
    rwa [h.proj_arctan, mul_nonneg_iff_of_pos_left (cos_arctan_pos a), sub_nonneg] at this
  · have := τ.proj_nonneg (θ := arctan b + π / 2 - π) (E := B) ⟨y.1.mono, (t.below₃ x.2 k.2).mono⟩
    rwa [τ.proj_sub_pi, h.proj_arctan, ← mul_neg, mul_nonneg_iff_of_pos_left (cos_arctan_pos b), neg_sub, sub_nonneg] at this

theorem between (k : Slopes σ δ a b E) (l : c < a) : τ.Between (arctan c) (arctan b) E := by
  obtain ⟨_, _⟩ := arctan_mem c; obtain ⟨_, _⟩ := arctan_mem b
  have e := h.heart.2 k.1
  refine ⟨isZero_lo.1 (by_contra fun n => ?_), isZero_hi.1 (by_contra fun n => ?_)⟩
  · have p := τ.proj_pos (θ := 0) (b := arctan c) (e.1.between_lo (arctan c)).mono n
    have q := τ.proj_nonneg (θ := arctan c + π / 2 - π) (e.1.between_lo (arctan c)).mono
    rw [← rank_eq_proj, h.re] at p
    rw [τ.proj_sub_pi, h.proj_arctan, ← mul_neg, mul_nonneg_iff_of_pos_left (cos_arctan_pos c)] at q
    nlinarith [k.sub (τ.isExt (arctan c) E) (h.heart.1 (e.lo _)) (h.heart.1 (e.hi _))]
  · have p := τ.proj_pos (θ := arctan b + π / 2) (b := π / 2) (e.2.between_hi (arctan b)).mono n
    rw [h.proj_arctan, mul_pos_iff_of_pos_left (cos_arctan_pos b)] at p
    linarith [k.quot (τ.isExt (arctan b) E) (h.heart.1 (e.lo _)) (h.heart.1 (e.hi _))]

theorem mass_le_of_slopes (k : Slopes σ δ (-b) b E) (p : 0 ≤ b) : τ.mass E ≤ (1 + b) * rank σ E := by
  refine (h.mass_le (b := (b * rank σ E - δ E) / 2) k.1 fun A B t x y => ?_).trans (by linarith)
  rw [rank_additive σ t, h.isTest.1 t]; linarith [k.sub t x y, k.quot t x y]

end IsShear

abbrev piece (τ : Stability D) (l ω : ℝ) (E : D) : D := τ.slice (arctan (l - ω)) (arctan l) E

namespace IsShear
variable (h : IsShear σ τ δ)
include h

theorem slopes_piece (l ω : ℝ) (E : D) : Slopes σ δ (l - ω) l (piece τ l ω E) := h.slopes (τ.between_slice ..)

theorem mass_piece {l : ℝ} (k : IsShear σ ρ fun E => (δ E - l * rank σ E) / ω) (p : 0 < ω) (E : D) :
    ρ.mass (piece τ l ω E) ≤ 2 * rank σ (piece τ l ω E) :=
  (k.mass_le_of_slopes (b := 1) (((h.slopes_piece l ω E).affine l p).mono (by simp [p.ne']) (by simp)) zero_le_one).trans (by norm_num)

theorem sum_piece (k : Slopes σ δ a b E) (p : 0 < ω) {n : ℕ} (l : b ≤ a + n * ω) {ζ : D → ℝ} (add : TriAdditive ζ) :
    ζ E = ∑ j ∈ .range (n + 1), ζ (piece τ (a + j * ω) ω E) := by
  have e := h.between (k.mono le_rfl l) (sub_lt_self a p)
  rw [← add.iso e.2.loIso]
  have z := add.zero (isZero_lo.2 e.1)
  have step l := add (τ.cuts_lo (arctan_strictMono.monotone (sub_le_self l p.le)) E).1
  clear e l
  induction n with
  | zero => rw [step]; simp [z]
  | succ n ih => rw [step, Finset.sum_range_succ, ← ih]; congr 4; push_cast; ring

end IsShear

def Strict (σ : Stability D) (δ : D → ℝ) (β : ℝ) : Prop := ∀ ⦃E⦄, σ.Between (-(π / 4)) (π / 2 + β) E → β * σ.mass E ≤ δ E

namespace Strict

theorem steep (h : Strict σ δ β) (l : β ≤ 1 / 2) : Steep σ δ β := fun _ b => have := pi_gt_three; h b.mono

theorem add (h : Strict σ δ β) (p : 0 ≤ β) {t : D → ℝ} (k : IsTest σ t (β / 2)) : Strict σ (fun E => δ E + t E) (β / 2) :=
  fun E b => by linarith [h (E := E) b.mono, k.ge E]

theorem slopes (h : Strict σ δ β) (l : β ∈ Ioc 0 (1 / 2)) (t : IsTest σ δ a) (o : 0 ≤ a) (e : σ.Between (-(π / 4)) (π / 4) E) :
    Slopes σ δ β (2 * a / β) E := by
  obtain ⟨p, l⟩ := l
  have := pi_gt_three
  refine ⟨e.mono, fun {A B} k x y => ?_, fun {A B} k x y => ?_⟩
  · grw [rank_le_mass]; exact h ⟨k.above₁ e.1 y.1, x.2.mono⟩
  have u := h ((y.1.between_lo (-(π / 2) + β)).shift (-1))
  rw [σ.mass_shift, t.1.shift_neg_one] at u
  have v := mass_le_rank (β := β) ((k.below₃ x.2 e.2).between_hi (-(π / 2) + β)).mono ⟨p.le, by angles⟩
  have c := σ.isExt (-(π / 2) + β) B
  have : δ B ≤ a * σ.mass (σ.hi (-(π / 2) + β) B) := by
    linarith [t.1 c, t.le (σ.hi (-(π / 2) + β) B), mul_nonneg p.le (σ.mass_nonneg (σ.lo (-(π / 2) + β) B))]
  rw [div_mul_eq_mul_div, le_div_iff₀ p, rank_additive σ c]
  nlinarith [mul_nonneg o (rank_nonneg (y.lo (-(π / 2) + β)))]

end Strict
end FormsAsCovers.Shear
