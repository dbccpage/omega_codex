import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Norm.ExponentialGrowth

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Strong
open FormsAsCovers.Close NumberField Polynomial
open GaussianFoundations.Ideles (DegOne)

theorem norm_tail_le {Y : GaussianFoundations.Flow} (θ z : Y) : ∀ {n} (μ : Fin n → Circle) {f : Y → ℂ} {c : ℝ}, (∀ k < n, ‖f (θ ^ k * z)‖ ≤ c) →
    ‖aeval (Span.act θ) (∏ i, (X - C (μ i : ℂ))) f z - f (θ ^ n * z)‖ ≤ (2 ^ n - 1) * c
  | 0, _, _, _, _ => by simp
  | n + 1, μ, f, c, h => by
    have e (k : ℕ) : aeval (Span.act θ) (X - C (μ (.last n) : ℂ)) f (θ ^ k * z) = f (θ ^ (k + 1) * z) - μ (.last n) * f (θ ^ k * z) := by simp [Span.act, pow_succ', mul_assoc]
    have := norm_tail_le θ z (μ ·.castSucc) (f := aeval (Span.act θ) (X - C (μ (.last n) : ℂ)) f) (c := 2 * c) fun k l => by
      grw [e, norm_sub_le, norm_mul, Circle.norm_coe, h _ (by omega), h _ (by omega)]; linarith
    grw [Fin.prod_univ_castSucc, map_mul, Module.End.mul_apply, norm_sub_le_norm_sub_add_norm_sub, this, e, sub_sub_cancel_left, norm_neg, norm_mul, Circle.norm_coe, h n (by simp)]
    exact le_of_eq (by ring)

variable {F : Type} [Field F] [NumberField F] (ρ : Recurrence F) {r : ℝ} (pos : 0 < r)
include pos

theorem exists_uniform_growth_bound (y : ℝ) : ∃ A ≥ (1 : ℝ), ∀ {Y : GaussianFoundations.Flow} {Fr : DegOne F → Y}, IsChebotarev Fr → ∀ ⦃f x c⦄, ρ.Holds Fr f →
    (∀ z, |Y.pos z - x| ≤ r → |f z| ≤ c) → ∀ z, |Y.pos z - x| ≤ y → |f z| ≤ A * c := by
  obtain ⟨s, s0, lt⟩ := exists_pos_mul_lt pos ρ.degree
  obtain ⟨N, far⟩ := exists_nat_ge (y / s)
  refine ⟨(2 ^ ρ.degree) ^ N, one_le_pow₀ (one_le_pow₀ one_le_two), fun {Y Fr} cheb f x c h small z l => ?_⟩
  replace l : |Y.pos z - x| ≤ r + N * s := by linarith [(div_le_iff₀ s0).1 far]
  clear far
  induction N generalizing z with
  | zero => simpa using small z (by simpa using l)
  | succ N ih =>
    obtain ⟨t, near⟩ : ∃ t, ∀ u ∈ Set.Icc (1 : ℝ) ρ.degree, |Y.pos z - x - u * t| ≤ r + N * s := by
      rw [abs_le, Nat.cast_succ] at l; have := mul_nonneg N.cast_nonneg s0.le
      obtain p | p := le_total 0 (Y.pos z - x)
      exacts [⟨s, fun u ⟨_, _⟩ => abs_le.2 (by constructor <;> nlinarith)⟩, ⟨-s, fun u ⟨_, _⟩ => abs_le.2 (by constructor <;> nlinarith)⟩]
    obtain ⟨μ, kills⟩ := Span.exists_roots ρ cheb (Y.real t)
    have pow (k : ℕ) : Y.pos (Y.real t ^ k) = k * t := by induction k <;> simp [*, pow_succ, Y.pos_mul, Y.pos_real, add_mul]
    have := norm_tail_le (Y.real t) ((Y.real t ^ ρ.degree)⁻¹ * z) μ (f := (f ·)) fun k m => (Complex.norm_real _).trans_le <| ih _ <|
      le_of_eq_of_le (by rw [Y.pos_mul, Y.pos_mul, Y.pos_inv, pow, pow]; ring_nf) (near (ρ.degree - k) ⟨le_sub_iff_add_le'.2 (mod_cast m), by simp⟩)
    rw [kills _ (Span.holds_iff.1 h), mul_inv_cancel_left, Pi.zero_apply, zero_sub, norm_neg, Complex.norm_real] at this
    have p := (abs_nonneg _).trans (ih (Y.real x) (by rw [Y.pos_real, sub_self, abs_zero]; positivity))
    exact this.trans (by rw [pow_succ]; linarith only [p])

theorem exists_one_growth (ℓ y : ℝ) : ∃ A ≥ (1 : ℝ), ∀ {Y : GaussianFoundations.Flow} {Fr : DegOne F → Y}, IsChebotarev Fr → ∀ ⦃f c⦄ (j : ℤ), ρ.Holds Fr f →
    (∀ z, |Y.pos z - j * ℓ| ≤ r → |f z| ≤ c) → ∀ z, |Y.pos z| ≤ y → |f z| ≤ A ^ j.natAbs * (A * c) := by
  obtain ⟨A, one, le⟩ := exists_uniform_growth_bound ρ pos (max y (r + |ℓ|))
  refine ⟨A, one, fun {Y _} cheb f c j h small z l => ?_⟩
  replace le := le cheb
  have step {i j : ℤ} {c} (e : |i - j| = 1) (small : ∀ z, |Y.pos z - j * ℓ| ≤ r → |f z| ≤ c) (z) (l : |Y.pos z - i * ℓ| ≤ r) := le h small z <| le_max_of_le_right <| by
    grw [abs_sub_le _ (i * ℓ), l, ← sub_mul, abs_mul, show |(i - j : ℝ)| = 1 from mod_cast e, one_mul]
  induction j generalizing c with
  | zero => simpa using le h small z (by simp [l])
  | succ j ih => exact (ih (c := A * c) (step (by simp) small)).trans_eq (by rw [show (j + 1 : ℤ).natAbs = (j : ℤ).natAbs + 1 by omega]; ring)
  | pred j ih => exact (ih (c := A * c) (step (by simp) small)).trans_eq (by rw [show (-j - 1 : ℤ).natAbs = (-j : ℤ).natAbs + 1 by omega]; ring)

end FormsAsCovers.Summit.Strong
