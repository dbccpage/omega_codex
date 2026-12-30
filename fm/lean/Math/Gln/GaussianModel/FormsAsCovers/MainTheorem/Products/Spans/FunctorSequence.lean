import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.Spans.FunctorRanks
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
namespace FormsAsCovers.Summit.Products.Spans
open CategoryTheory RamanujanBound RamanujanBound.Axes FormsAsCovers.Hall.Angles Filter Topology Polynomial

structure Lens (r w : ℕ) (K c : ℝ) where
  (ε N : ℝ)
  q : ℕ
  pos : 0 < ε ∧ 0 < N
  q0 : 0 < q
  w0 : 0 < w
  μ : Type
  [finite : Fintype μ]
  mat : Fin (r + 1) → Fin (r + 1) → Matrix μ μ (Pol r)
  forms (i j : Fin (r + 1)) : Forms (2 * (w * q)) (mat i j)
  [nonempty : Nonempty μ]
  φ : Weights
  f : Fin (r + 1) → ℝ
  weights {p : ℝ[X]} : p.natDegree ≤ r → φ.sum (fun k => p.eval (k / q + w : ℝ)) = (r + 1) * Fintype.card μ * ∑ j, f j * p.eval (c * j)
  main (g : Ground r) : ∃ (F : g.Mod ⥤ g.Mod) (_ : F.Additive), Nonempty (Local g.z F (w * q) mat) ∧ (∀ [BigLength g.R], Counts g.z F (w * q) φ) ∧
    ∀ [BigLength g.R] [Algebra ℚ g.R] {𝔸 : Axes g.𝒜 r} (l : Ordinary.Levels 𝔸), l.g = 1 → g.z.NoZero 𝔸 → g.z.h = l.deg (q : ℚ)⁻¹ →
      ∃ (_ : Derives 𝔸 𝔸 F) (τ : Stability (l.divisible.setting g.R one_pos).D) (j : ℤ), Regular.Good τ (Ordinary.ideal r) K ∧
        (∀ X : 𝔸.Mod g.R, isFin _ ((derive 𝔸 𝔸 F).obj X.obj)) ∧ Ordinary.Computes τ 0 ε fun X : 𝔸.Mod g.R => (((derive 𝔸 𝔸 F).obj X.obj).hl 0 j).toReal / N

attribute [instance] Lens.finite Lens.nonempty

theorem exists_lenses {r : ℕ} [NeZero r] (moment : ∀ s : Scale r, 0 < ∑ n, (s.coef n).im * n.1) : ∃ K, ∃ w > 0, ∀ c > 0,
    ∃ (L : ℕ → Lens r w K c) (f : _), Tendsto (L · |>.ε) atTop (𝓝 0) ∧ Tendsto (L · |>.f) atTop (𝓝 f) ∧ 0 < ∑ j, f j := by
  obtain ⟨K, -, κ, κ0, C, C', w, w0, h⟩ := exists_lens moment
  refine ⟨K, w, w0, fun c c0 => ?_⟩
  let b (j : Fin (r + 1)) := (Lagrange.basis .univ (fun j : Fin (r + 1) => c * j) j).comp (X + .C (w : ℝ))
  let B (j) := ∑ i ∈ .range ((b j).natDegree + 1), |(b j).coeff i| * (C' ^ i * (C' * C'))
  have this (n : ℕ) : ∃ L : Lens r w K c, L.ε = 1 / (n + 1) ∧ L.f ∈ Set.Icc (-B) B ∧ κ ≤ |C' * (r + 1) * C| * ∑ j, L.f j := by
    obtain ⟨q, q0, N, N0, μ, _, mat, φ, fair, large, small, forms, main⟩ := h (1 / (n + 1)) (by positivity)
    have : 0 ≤ C' := nonneg_of_mul_nonneg_left (by simpa using (abs_nonneg _).trans (fair.upper 0)) (mul_pos κ0 N0)
    have total := pos_of_mul_pos_right ((mul_pos κ0 N0).trans_le fair.lower) this
    have μ0 := total.trans_le large
    have : Nonempty μ := Fintype.card_pos_iff.1 (mod_cast μ0)
    obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = (r + 1) * Fintype.card μ := ⟨_, rfl⟩
    have Q0 : 0 < Q := by rw [hQ]; positivity
    have weights {p : ℝ[X]} (l : p.natDegree ≤ r) : φ.sum (fun k => p.eval (k / q + w : ℝ)) = Q * ∑ j, φ.sum (fun k => (b j).eval (k / q : ℝ)) / Q * p.eval (c * j) := by
      conv_lhs => rw [Lagrange.eq_interpolate (s := .univ) (f := p) (v := fun j : Fin (r + 1) => c * j) (fun _ _ _ _ e => Fin.ext (by simpa [c0.ne'] using e))
        (degree_le_natDegree.trans_lt (mod_cast by simpa))]
      simp only [Finset.mul_sum, ← mul_assoc, mul_div_cancel₀ _ Q0.ne']
      simp only [Weights.sum, Lagrange.interpolate_apply, eval_finsetSum, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; simp [b, mul_assoc, mul_comm (eval _ p)]
    have le (j) : |φ.sum (fun k => (b j).eval (k / q : ℝ)) / Q| ≤ B j := by
      rw [show φ.sum (fun k => (b j).eval (k / q : ℝ)) = ∑ i ∈ .range ((b j).natDegree + 1), (b j).coeff i * φ.sum fun k => (k / q) ^ i by
        simp only [Weights.sum, eval_eq_sum_range, Finset.mul_sum, mul_left_comm (φ.w _)]; exact Finset.sum_comm, abs_div, abs_of_pos Q0, div_le_iff₀ Q0, Finset.sum_mul]
      exact (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => by grw [abs_mul, fair.upper, fair.lower, large,
        show (Fintype.card μ : ℝ) ≤ Q from hQ ▸ le_mul_of_one_le_left μ0.le (by simp)]; linarith)
    refine ⟨⟨_, N, q, ⟨by positivity, N0⟩, q0, w0, μ, mat, forms, φ, fun j => φ.sum (fun k => (b j).eval (k / q : ℝ)) / Q, fun l => (weights l).trans congr($hQ * _),
      main⟩, rfl, ⟨fun j => (abs_le.1 (le j)).1, fun j => (abs_le.1 (le j)).2⟩, ?_⟩
    have e := weights (p := 1) (by simp); simp only [eval_one, mul_one] at e; dsimp only
    have lower := fair.lower; rw [e] at lower total
    have := pos_of_mul_pos_right total Q0.le
    generalize ∑ j, φ.sum (fun k => (b j).eval (k / q : ℝ)) / Q = s at *
    grw [hQ, small] at lower; grw [← le_abs_self]; exact le_of_mul_le_mul_right (by linarith) N0
  choose L ε mem pos using this
  obtain ⟨f, -, k, mono, lim⟩ := isCompact_Icc.tendsto_subseq mem
  refine ⟨L ∘ k, f, (tendsto_one_div_add_atTop_nhds_zero_nat.comp mono.tendsto_atTop).congr fun _ => (ε _).symm, lim, pos_of_mul_pos_right
    (κ0.trans_le (ge_of_tendsto' ((tendsto_finsetSum _ fun j _ => tendsto_pi_nhds.1 lim j).const_mul |C' * (r + 1) * C|) fun _ => pos _)) (abs_nonneg _)⟩

end FormsAsCovers.Summit.Products.Spans
