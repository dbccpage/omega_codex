import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.RectangleDoubleCuts
import Gln.GaussianModel.RankTwo.Foundations.Cuts.WideCutVanishing
import Gln.GaussianModel.RankTwo.Foundations.SampledSystems.PetridisInequality

namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Samp
variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P : Type} {w : Weight P} [w.IsMean] {X Y Z R D F V V' : Samp K P}
  {a b x y r v v' μ ε γ ρ e η δ s s' t τ C Λ : ℝ}

theorem cut_vanishes_of_degree {p A : ℝ} (h : R.HasCut w V ((1 + γ) * p / (v * A)) r ε) (kx : X.HasRank w x) (kv : V.HasRank w v) (kz : Z.HasRank w ρ)
    (block : (1 - ε) * (A * μ * (ρ * v)) ≤ (Z * V).hull w (A * μ)) (low : (1 - ε) * (p * μ * (x * ρ)) ≤ (X * Z).hull w (p * μ))
    (high : (X * R * Z).hull w (4 * (p * μ)) ≤ (1 + ε) * ((2 + γ) * p * μ) * (x * r * ρ)) (l : ε ≤ η) (g1 : γ ≤ 1)
    (pos : 0 < γ ∧ 0 < p ∧ 0 < A ∧ 0 < μ ∧ 0 < x ∧ 0 < v ∧ 0 < ρ) : X.SurvivingShareLE w V ((1 + γ) * p / (v * A)) (η * (x * v)) (24 / γ * η * x) := by
  obtain ⟨_, _, _, _, _, _, _⟩ := pos
  have := h.generates.nonneg
  have := this.trans l
  have e (c : ℝ) : c / (v * A) * v * (A * μ) = c * μ := by field_simp
  refine (h.survivingShareLE_of_wide_cut (a := p / (v * A)) (ν := A * μ) (kx.generates.mono ‹_›) kv kz (by gcongr; nlinarith) (by simpa [mul_assoc] using block)
    (by rw [e]; simpa [mul_assoc] using low) ?_ η).mono le_rfl (by simp) ?_
  · rw [← mul_div_assoc, ← add_div, e, e]
    exact (Samp.hull_mono _ _ (by linear_combination 2 * p * μ * g1)).trans (high.trans_eq (by rw [Weight.IsMean.mass_eq]; ring))
  · rw [show (1 + γ) * p / (v * A) / ((1 + γ) * p / (v * A) - p / (v * A)) = (1 + γ) / γ by rw [← sub_div, add_mul, one_mul, add_sub_cancel_left]; field_simp]
    grw [l, show (1 + γ) / γ ≤ 2 / γ by gcongr; linarith] <;> simp <;> first | positivity | exact le_of_eq (by ring)

omit [w.IsMean] in
theorem hull_le_of_cut_vanishes (d : X.SurvivingShareLE w V t η δ) (m : (X * V).MultLE w μ η) (size : V.size = 1) (p : 0 ≤ t := by positivity) (q : 0 < μ := by positivity)
    (l : 0 ≤ Λ := by positivity) : X.hull w Λ ≤ (t + 1) * (X * V).hull w μ + Λ * δ := by
  rw [← sub_le_iff_le_add, ← div_le_iff₀' (by positivity)]
  refine le_hull_of_forall_isSub_for_cost fun L i => ?_
  obtain ⟨L', i', c, s⟩ := (m.isSub i).dimLE
  have := (d.dimLE (d := (X * V).size - L.size + μ * w L.rank) ⟨L', i'.trans i, by linarith, s⟩ p (by simp [size])).hull_le Λ
  rw [size, inv_one] at this
  rw [div_le_iff₀' (by positivity)]; linarith

theorem IsRect.le_hull (h : IsRect w X V V' x v v' a b μ C ε γ) (c : Y.HasDoubleCut w V V' s s' y e) (i : F.IsSub X) (p : 0 ≤ s) (p' : 0 ≤ s')
    (f : (1 - ρ) * ((1 + γ) * a * v * ((1 + γ) * b * v' * μ) * x) ≤ F.hull w ((1 + γ) * a * v * ((1 + γ) * b * v' * μ))) :
    letI Λ := ((1 + γ) * a + s) * v * (((1 + γ) * b + s') * v' * μ)
    (1 - (ρ + 2 * γ + 3 * e)) * (Λ * (y * x)) ≤ (Y * F).hull w Λ := by
  obtain ⟨_, _, _, _, _, _, _, _, _⟩ := h.pos
  obtain ⟨kx, kv, kv'⟩ := h.rank
  have kf := kx.le.sub i
  have i := i.isPart
  have step {X V : Samp K P} {t v μ η δ ρ x} (d : X.SurvivingShareLE w V t η δ) (m : (X * V).MultLE w μ η) (size : V.size = 1) (fine : 1 ≤ γ * t)
      (f : (1 - ρ) * ((1 + γ) * t * v * μ * x) ≤ X.hull w ((1 + γ) * t * v * μ)) (l : δ ≤ γ * x) (_ : 0 < t := by positivity) (_ : 0 < μ := by positivity)
      (_ : 0 < v := by positivity) : (1 - (ρ + γ)) * (μ * (x * v)) ≤ (X * V).hull w μ := by
    have := (X * V).hull_nonneg w (Λ := μ)
    refine le_of_mul_le_mul_left (a := (1 + γ) * t) ?_ (by positivity)
    linear_combination f.trans (hull_le_of_cut_vanishes d m size) + (X * V).hull w μ * fine + (1 + γ) * t * v * μ * l
  have small (n : ℕ) (l : n ≤ 6 := by omega) := (h.le n 6).trans h.small
  have m : (F * V * V').MultLE w μ (ε * (x * v * v')) := by simpa using h.mult.isPart ((i.mul_right V).mul_right V')
  have d (η l) : (F * V').SurvivingShareLE w V a (η * (x * v) * v') (C * η * x * v') := ((h.productVanishingBound η l).isPart (i.mul_right _)).mono le_rfl (by linarith) (by linarith)
  have d' (η l) : (F * V).SurvivingShareLE w V' b (η * (x * v') * v) (C * η * x * v) := ((h.dies' η l).isPart (i.mul_right _)).mono le_rfl (by linarith) (by linarith)
  have m₁ := ((d' ε le_rfl).multLE (m.mono le_rfl (by linarith)) kv'.le (p := by simp [h.size])).mono (μ' := (1 + γ) * b * v' * μ) (δ' := C ^ 1 * ε * (x * v))
    (by rw [h.size.2]; linear_combination v' * μ * h.fine.2) (by linarith)
  have m₂ := ((d ε le_rfl).multLE (mul_right_comm F V V' ▸ m.mono le_rfl (by linarith)) kv.le (p := by simp [h.size])).mono (μ' := (1 + γ) * a * v * μ)
    (δ' := C ^ 1 * ε * (x * v')) (by rw [h.size.1]; linear_combination v * μ * h.fine.1) (by linarith)
  have f₁ := step ((d _ (h.self_le 1)).of_mul kv') m₁ h.size.1 h.fine.1 f (by linear_combination x * small 2)
  have f₂ := step (ρ := ρ) (v := v') (x := x) ((d' _ (h.self_le 1)).of_mul kv) m₂ h.size.2 h.fine.2 (by convert f using 2 <;> ring)
    (by linear_combination x * small 2)
  have f₃ := step (d' ε le_rfl) (m.mono le_rfl (by linarith)) h.size.2 h.fine.2 f₁ (by linear_combination x * v * small 1)
  obtain ⟨ky, U, u, c, c'⟩ := c
  have := c.pos; have := c'.generates.nonneg; have := pos_of_mul_pos_right c'.generates.pos c.pos.le
  have n₀ := (c.mul_right kf).newton kv.le ((1 + γ) * a * v * ((1 + γ) * b * v' * μ) + s' * v' * ((1 + γ) * a * v * μ)) ((1 + γ) * b * v' * μ + s' * v' * μ)
  have n₁ := c'.newton kv'.le kf ((1 + γ) * a * v * ((1 + γ) * b * v' * μ)) ((1 + γ) * a * v * μ)
  have n₂ := c'.newton kv'.le (kf.mul kv.le) ((1 + γ) * b * v' * μ) μ
  rw [← mul_assoc U] at n₂
  rw [show _ + s * v * _ = ((1 + γ) * a + s) * v * (((1 + γ) * b + s') * v' * μ) by ring, kv.mean_eq] at n₀
  simp only [Weight.IsMean.mass_eq] at n₀ n₁ n₂
  refine le_of_mul_le_mul_left ?_ c.pos
  have slack : 0 ≤ u * y * x * v * v' * μ * ((1 + γ) * (2 * (γ + e) * (1 + γ) * a * b + (γ + e) * (a * s' + s * b))) := by positivity
  linear_combination n₀ + n₁ + s * n₂ + u * y * (f + s' * f₂ + s * f₁ + s * s' * f₃) + slack

theorem exists_tame (k : D.HasRank w r) (lo : (1 - τ ^ 2) * (μ * x) ≤ X.hull w Λ) (hi : (X * D).hull w Λ ≤ (1 + τ ^ 2) * (μ * x) * r) (p : 0 < τ) (q : 0 < r)
    (l : 0 ≤ Λ) : ∃ F : Samp K P, F.IsSub X ∧ X.size - F.size ≤ 2 * τ * (μ * x) ∧ ∀ M, (F * M * D).hull w Λ ≤ (1 + τ) * r * (F * M).hull w Λ := by
  obtain ⟨F, i, m, h⟩ := X.exists_petridis (w := w) D ((1 + τ) * r) l
  refine ⟨F, i, le_of_mul_le_mul_left ?_ (mul_pos p q), fun M => ?_⟩
  · have := k.ge.mul_hull_le F l
    rw [mul_comm D] at this
    linear_combination m X (.refl _) + this + r * (i.hull_le_add (w := w) l + lo) + hi
  rw [← div_le_iff₀' (by positivity)]
  refine le_hull_of_forall_isSub_for_cost fun L j => (div_le_iff₀' (by positivity)).2 ?_
  have := L.mean_rank_nonneg w
  grw [h M L j, hull_le_mul, k.mean_mul]
  linarith [show 0 ≤ τ * r * (Λ * w L.rank) by positivity]

end RankTwoForms.Heights.ExactFrameFilter
