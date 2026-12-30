import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Sections.Restriction.Mean

noncomputable section
namespace GaussianFoundations.Points.Construction.Flat
open Filter Topology MeasureTheory Rules Lin.Sub
variable {L : Lin} [World L] [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.spectrum.Growth] {U I ι : Type} [AddCommGroup U] [Module ℝ U]
  [ShiftRightModule c.spectrum U] [FiniteDimensional ℝ U] [Finite ι] {ψ σ : Z → ℝ} {W : Stages c U I} {𝒰 : Ultrafilter I} {X Y : W.Family ι} {x v : U}
  {C ε r₁ r₂ : ℝ} {B : Set U} {δ : ∀ n, (W n).J → Form U}

def Piece.weighted (P : Piece c U) (X Y : L.Sub ι) (b T : ℝ) (p : U) (t : ℝ) : ℝ := P.h0 p P.bot X (t + T) + P.h0 p X Y (t + b) + P.h0 p Y P.top (t + -T)

namespace Piece.Fin
variable {P : Piece c U} {X Y : L.Sub ι} (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) (b T : ℝ)
include h h' l

theorem integrable_weighted (s : c.spectrum.Divisor ψ) (x v : U) (k : Continuous σ) (i : Integrable σ (graphs ψ)) (g : Form U) :
    Integrable (fun z => P.weighted X Y b T (Probe.shift z x + v) (σ z - 2 * g.bil (Probe.shift z x) v)) (graphs ψ) := by
  have := finite_graphs s
  have j := i.sub' (integrable_affine s 0 (g.kappa x v) 0)
  have co := (g.kappa x v).continuous_eval
  simp only [zero_mul, zero_add, add_zero] at j
  have key {X Y : L.Sub ι} (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) (u : ℝ) := h.integrable_h0 h' l s x v (by fun_prop) (j.fun_add (integrable_const u))
  simp only [← g.eval_kappa]
  exact ((key P.fin_bot h h.bot_le T).fun_add (key h h' l b)).fun_add (key h' P.fin_top h'.le_top (-T))

theorem weighted_le (p) (t u : ℝ) : P.weighted X Y b T p (t - u) ≤ P.h0 p X Y 0 - P.ht p X + (t + T) * P.rk X + max (t + b) 0 * (P.rk Y - P.rk X) +
    P.price p X (T + t) + P.price p Y (T + -t) + Nat.card ι * (P.size * |u|) := by
  have key {X Y : L.Sub ι} (h : P.Fin X) (h' : P.Fin Y) (l : X ≤ Y) (w : ℝ) : P.h0 p X Y (t - u + w) ≤ P.h0 p X Y (t + w) + |u| * (P.rk Y - P.rk X) :=
    (h.h0_le_add_max h' l p (t + w) _).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (by grind) (sub_nonneg.2 (P.rk_mono l))))
  have a₁ := key P.fin_bot h h.bot_le T
  have a₃ := key h' P.fin_top h'.le_top (-T)
  have a₄ := h.h0_le_add_max h' l p 0 (t + b)
  have e := P.has_bot.h0_sub_h1 h.toHas p (t + T)
  simp only [rk_bot, rk_top, Piece.ht_bot, sub_zero] at a₁ a₃ a₄ e
  rw [Piece.weighted, price, price, add_comm T t, show -(T + -t) = t + -T by ring]
  linarith [key h h' l b, h.h0_nonneg P.fin_top h.le_top p (-(t + T)), P.fin_bot.h1_nonneg h' h'.bot_le p (T + -t)]

end Piece.Fin

namespace Stages
variable (s : c.spectrum.Divisor ψ) (size : Tendsto (fun n => (W n).size) 𝒰 (𝓝 1))
  (near : ∀ q : Form U, q.PosDef → ∀ᶠ n in 𝒰, ∀ x, (W n).sum (fun j => (W n j).size * δ n j x ^ 2) ≤ q x ^ 2)
include s size near

theorem mean_round (x v : U) (pos : 0 < ε) : ∃ f : Z → ℝ, Integrable f (graphs ψ) ∧ ∫ z, f z ∂graphs ψ ≤ ε ∧
    ∀ᶠ n in 𝒰, ∀ z, (W n).sum (fun j => (W n j).size * |2 * (δ n j).bil (Probe.shift z x) v|) ≤ f z := by
  obtain ⟨q, p⟩ := Form.exists_posDef U
  have i := (integrable_form s q x v).fun_add (integrable_form s q x (-v))
  obtain ⟨t, d, l⟩ := exists_pos_mul_lt pos (∫ z : Z, q (Probe.shift z x + v) + q (Probe.shift z x + -v) ∂graphs ψ)
  refine ⟨_, i.mul_const t, by rw [integral_mul_const]; exact l.le, ?_⟩
  filter_upwards [near (t • q) fun y n => mul_pos d (p y n), size.eventually_le_const (u := 3) (by norm_num)] with n h size z
  have key (y) : (W n).sum (fun j => (W n j).size * |δ n j y|) ≤ 2 * (t * q y) := by
    obtain rfl | ne := eq_or_ne y 0
    · simp
    have pos := mul_pos d (p y ne)
    have : 2 * (t * q y) * (W n).sum (fun j => (W n j).size * |δ n j y|) ≤ (W n).sum (fun j => (W n j).size * δ n j y ^ 2) + (t * q y) ^ 2 * (W n).size := by
      gather_sums
      refine (W n).sum_le fun j => ?_
      rw [← sq_abs (δ n j y)]; linarith [mul_nonneg (W n j).size_nonneg (sq_nonneg (|δ n j y| - t * q y))]
    grw [h y, size, Form.smul_apply] at this
    exact le_of_mul_le_mul_left (by linarith) pos
  have : 2 * (W n).sum (fun j => (W n j).size * |2 * (δ n j).bil (Probe.shift z x) v|) ≤ (W n).sum (fun j => (W n j).size * |δ n j (Probe.shift z x + v)|) +
      (W n).sum (fun j => (W n j).size * |δ n j (Probe.shift z x + -v)|) := by
    gather_sums
    refine (W n).sum_le fun j => ?_
    rw [← mul_add, mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (W n j).size_nonneg
    simp only [Form.apply_add, Form.apply_neg, map_neg]; grind
  linarith [key (Probe.shift z x + v), key (Probe.shift z x + -v)]

theorem mean_weighted (h : W.Fin X) (h' : W.Fin Y) (l : X ≤ Y) (bX : W.BestOn 𝒰 X B) (bY : W.BestOn 𝒰 Y B) (m : ∀ z : Z, Probe.shift z x + v ∈ B)
    (tX : Tendsto (fun n => (W n).rk (X n)) 𝒰 (𝓝 r₁)) (tY : Tendsto (fun n => (W n).rk (Y n)) 𝒰 (𝓝 r₂))
    (low : ∀ ε > 0, ∀ᶠ n in 𝒰, ∫ z : Z, (W n).h0 (Probe.shift z x + v) (X n) (Y n) 0 - (W n).ht (Probe.shift z x + v) (X n) ∂graphs ψ ≤ C + ε)
    (k : Continuous σ) (i : Integrable σ (graphs ψ)) (b : ℝ) (pos : 0 < ε) : ∀ᶠ T in atTop, ∀ᶠ n in 𝒰,
      (W n).sum (fun j => ∫ z, (W n j).weighted (X n j) (Y n j) b T (Probe.shift z x + v) (σ z - 2 * (δ n j).bil (Probe.shift z x) v) ∂graphs ψ) ≤
        C + (∫ z, σ z + T ∂graphs ψ) * r₁ + (∫ z, max (σ z + b) 0 ∂graphs ψ) * (r₂ - r₁) + ε := by
  have := finite_graphs s
  have p : 0 < ε / 5 := by positivity
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt p (Nat.card ι : ℝ)
  obtain ⟨f₃, i₃, m₃, l₃⟩ := mean_round s size near x v hη
  filter_upwards [bX.price_eventually_stageDegreeExcess_shift_le s h size m i p, bY.price_eventually_stageDegreeExcess_shift_le s h' size m i.fun_neg p] with T ⟨f₁, i₁, m₁, l₁⟩ ⟨f₂, i₂, m₂, l₂⟩
  filter_upwards [l₁, l₂, l₃, low _ p, ((tX.const_mul (∫ z, σ z + T ∂graphs ψ)).add ((tY.sub tX).const_mul (∫ z, max (σ z + b) 0 ∂graphs ψ))).eventually_le_const
    (lt_add_of_pos_right _ p)] with n l₁ l₂ l₃ low rank
  have int (j) := (h.piece n j).integrable_weighted (h'.piece n j) (l n j) b T s x v k i (δ n j)
  have j₀ := (h.integrable_h0 s h' l n x v).sub' (h.integrable_ht s n x v)
  have j₁ := (i.fun_add (integrable_const T)).mul_const ((W n).rk (X n))
  have j₂ := (i.fun_add (integrable_const b)).pos_part.mul_const ((W n).rk (Y n) - (W n).rk (X n))
  have j₃ := (j₀.fun_add j₁).fun_add j₂
  rw [← (W n).integral_sum int]
  refine (integral_mono ((W n).integrable_sum int) (((j₃.fun_add i₁).fun_add i₂).fun_add (i₃.const_mul (Nat.card ι : ℝ))) fun z => ?_).trans ?_
  · dsimp only
    grw [← l₁ z, ← l₂ z, ← l₃ z]
    gather_sums
    exact (W n).sum_le fun j => (h.piece n j).weighted_le (h'.piece n j) (l n j) ..
  · rw [integral_add ((j₃.fun_add i₁).fun_add i₂) (i₃.const_mul _), integral_add (j₃.fun_add i₁) i₂, integral_add j₃ i₁, integral_add (j₀.fun_add j₁) j₂,
      integral_add j₀ j₁, integral_mul_const, integral_mul_const, integral_const_mul]
    linarith [mul_le_mul_of_nonneg_left m₃ (Nat.card ι).cast_nonneg]

end Stages
end GaussianFoundations.Points.Construction.Flat
