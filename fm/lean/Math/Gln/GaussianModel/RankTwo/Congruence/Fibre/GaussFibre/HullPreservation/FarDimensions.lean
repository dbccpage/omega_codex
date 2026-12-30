import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Dimension

namespace RankTwoForms.Congruence.Fibre.Keeps
open GaussianFoundations Component Heights.Complete Filter Topology MeasureTheory

structure IsFar (r C n : ℝ) (f : Level) : Prop where
  r_ge : 2 * C ≤ r
  n_mem : n ∈ Set.Icc (1 / 2) 1
  abs_le (Λ) : |f Λ| ≤ C - 1
  mean : |∫ Λ, f Λ| ≤ 1 / r ^ 2

namespace IsFar
variable {r C n θ : ℝ} {f : Level} (h : IsFar r C n f)
include h

theorem one_le : 1 ≤ C := by
  obtain ⟨Λ⟩ := nonempty_of_isProbabilityMeasure (volume : Measure Lattices.Lat)
  linarith [h.abs_le Λ, abs_nonneg (f Λ)]

theorem two_le : 2 ≤ r := by linarith [h.one_le, h.r_ge]

theorem zero : IsFar r C n 0 := ⟨h.r_ge, h.n_mem, by simp [h.one_le], by simp; positivity⟩

theorem abs_order (Λ) : |n + r * f Λ| ≤ C * r := by
  have := _root_.abs_le.1 (h.abs_le Λ)
  rw [_root_.abs_le]; constructor <;> nlinarith [h.two_le, h.n_mem.1, h.n_mem.2]

theorem b_le : C * r ≤ n * r ^ 2 := by nlinarith [h.two_le, h.n_mem.1, h.r_ge, sq_nonneg r]

theorem valid : (Kind.far r C n f).Valid := by
  have := h.one_le; have := h.two_le; have := h.n_mem.1
  refine ⟨?_, ?_, fun Λ => ?_, ?_⟩ <;> dsimp [Kind.far] <;> try positivity
  linarith [le_of_abs_le (h.abs_order Λ)]

theorem abs_mean : |r * ∫ Λ, f Λ| ≤ 1 / r := by
  have := h.two_le
  grw [abs_mul, h.mean, abs_of_pos (by positivity)]; exact le_of_eq (by field_simp)

omit h in
theorem integral_m : ∫ Λ, (Kind.far r C n f).m Λ = C * r - n - r * ∫ Λ, f Λ := by
  simp [integral_sub (integrable_const (C * r - n)) (f.integrable_of_isFiniteMeasure.const_mul r), integral_const_mul]

variable {K : Lin} [Tensor K] [ValuedField K] {P : Type} {𝓢 : Surface K P} [Counted 𝓢] (𝓕 : Frames 𝓢)

theorem le_vol : (n ^ 2 - ∫ Λ, f Λ ^ 2) * r ^ 2 - 2 * r ≤ 𝓕.vol (.far r C n f) := by
  refine le_trans ?_ (𝓕.le_vol h.valid)
  have e (Λ) : density (n * r ^ 2) (C * r) (C * r) ((Kind.far r C n f).m Λ) =
      (n * r ^ 2 - n) * (C * r - n) - (n * r ^ 2 + C * r - 2 * n) * r * f Λ + r ^ 2 * f Λ ^ 2 := by
    have := le_of_abs_le (h.abs_order Λ)
    dsimp [density, Kind.far]; rw [posPart_eq_self.2 (by linarith [h.b_le]), posPart_eq_self.2 (by linarith)]; ring
  have i : Integrable f := f.integrable_of_isFiniteMeasure
  have j : Integrable (f · ^ 2) := (f.map (· ^ 2)).integrable_of_isFiniteMeasure.congr (.of_forall (by simp))
  simp only [Kind.far_a, Kind.far_b, Kind.far_k, e]
  rw [integral_add (by fun_prop) (j.const_mul _), integral_sub (by fun_prop) (by fun_prop), integral_const, integral_const_mul, integral_const_mul]
  have c := h.one_le; have r2 := h.two_le; have ⟨n0, n1⟩ := h.n_mem
  have cr : 2 ≤ C * r := by nlinarith
  have : (n * r ^ 2 + C * r - 2 * n) * -(r * ∫ Λ, f Λ) ≤ 2 * r := calc
    _ ≤ (n * r ^ 2 + C * r - 2 * n) * (1 / r) := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans h.abs_mean) (by linarith [h.b_le])
    _ ≤ _ := by rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [h.b_le, sq_nonneg r]
  simp only [probReal_univ, one_smul]; nlinarith [mul_nonneg (by linarith : 0 ≤ n) (by linarith : 0 ≤ C * r - n)]

theorem dim_le (p : 1 / r ≤ θ) (l : θ ≤ 1 / 2) : 𝓕.dim (.far r C n f) θ ≤ (n + 2 * θ) * (n * r ^ 2 + 4 * (C * r)) := by
  have c := h.one_le; have r2 := h.two_le; have ⟨n0, n1⟩ := h.n_mem; have ⟨lo, hi⟩ := _root_.abs_le.1 h.abs_mean
  have cr : 2 ≤ C * r := by nlinarith
  have : 0 < θ := lt_of_lt_of_le (by positivity) p
  refine (𝓕.dim_le h.valid (t := 2 * (C * r)) this (by dsimp [Kind.far]; linarith) (fun Λ => ?_) (by rw [integral_m]; dsimp [Kind.far]; linarith)).trans ?_
  · have := _root_.abs_le.1 (h.abs_order Λ)
    dsimp [Kind.far]; rw [min_eq_right h.b_le]; constructor <;> linarith
  rw [integral_m]; dsimp [Kind.far]; rw [max_eq_left (by linarith)]
  apply mul_le_mul <;> linarith [h.b_le]

theorem counts {d : ℝ} (d0 : 0 < d) (d1 : d ≤ 1) (large : 32 * C ≤ r * d) :
    (1 - (∫ Λ, f Λ ^ 2) / n ^ 2 - d) * (n ^ 2 * r ^ 2) ≤ 𝓕.vol (.far r C n f) ∧ 𝓕.dim (.far r C n f) (d / 8) < (1 + d) * (n ^ 2 * r ^ 2) := by
  have := h.two_le; have := h.one_le; have n0 := h.n_mem.1
  have a : 8 ≤ r * d := by linarith
  constructor
  · refine le_trans ?_ (h.le_vol 𝓕)
    have : 2 ≤ n ^ 2 * (r * d) := by grw [← a, ← n0]; norm_num
    field_simp; linarith
  calc _ ≤ _ := h.dim_le 𝓕 (by field_simp; linarith) (by linarith)
    _ ≤ (n + n * d / 2) * (n * r ^ 2 + n * (r * d) / 4 * r) := by rw [← mul_assoc 4]; gcongr (_ + ?_) * (_ + ?_ * _) <;> nlinarith
    _ = (1 + d / 2) * (1 + d / 4) * (n ^ 2 * r ^ 2) := by ring
    _ < _ := by gcongr ?_ * _; nlinarith

end IsFar
end RankTwoForms.Congruence.Fibre.Keeps
