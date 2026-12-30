import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Degree
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.Main
import Gln.GaussianModel.MaassForms.Variety.StableHull.CorankInOneField

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] (V : Variety Ω) {ε η Λ : ℝ} {p q : Sys Ω × ℝ} {N : Sys Ω}

def Controls (ε : ℝ) (p q : Sys Ω × ℝ) : Prop := ∀ ⦃N K : Sys Ω⦄ ⦃Λ⦄, N.Over V.const ⊤ → K.IsSub V.const (p.1 * N) → 0 ≤ Λ →
  (q.1 * N).hull V.const (q.2 * Λ) / q.2 ≤ K.rank / (p.1 * N).rank * ((q.1 * K).hull V.const (q.2 * Λ) / q.2) + ε * Λ +
    ((p.1 * N).size - K.size) / (p.1 * N).rank / p.2

variable {V} in
theorem Controls.hull_le (h : V.Controls ε p q) (a : p.1.Over V.const V.field ∧ 0 < p.2) (b : q.1.Over V.const V.field ∧ 0 < q.2)
    (n : V.const N.source) (l : 0 ≤ Λ) (e0 : 0 ≤ ε) :
    (q.1 * N).hull V.const (q.2 * Λ) / q.2 ≤ (p.1 * N).hull V.const (p.2 * Λ) / p.2 + ε * Λ := by
  obtain ⟨⟨a, _⟩, b, q0⟩ := And.intro (a.imp_left Sys.Over.top) b
  obtain z | z := N.rank_nonneg.eq_or_lt'
  · simpa [Sys.hull, z] using mul_nonneg e0 l
  have n : N.Over V.const ⊤ := ⟨n, trivial, z⟩
  obtain ⟨K, k, e, -⟩ := Sys.exists_minimiser (a.mul n).source (Λ := p.2 * Λ) (by positivity)
  have := (a.mul n).pos
  have := K.rank_nonneg
  grw [h n k l, Sys.hull_le (Sys.source_mem_mul b.source k.source) (mul_nonneg q0.le l), Sys.hull_eq_div, e]
  exact le_of_eq (by field)

theorem eventually_pad_pow (e : 0 < ε) (w : 0 < η) (f : Filter ℝ := atTop) [V.Scales f] :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ s in f, ∀ᶠ m in V.pads (s / n), ∀ᶠ q in V.pads (η * s),
    q.2 * s ^ 2 * (1 - ε) ≤ (q.1 * m.1 ^ n).hull V.const (q.2 * s ^ 2) := by
  obtain ⟨δ, d, h⟩ := V.transfer e one_pos w f
  obtain ⟨n₀, h⟩ := h 0 1 one_pos
  filter_upwards [eventually_ge_atTop n₀, eventually_gt_atTop 0] with n l z
  have z : (0 : ℝ) < n := by positivity
  filter_upwards [V.scale_div z h, V.scale_pos f] with s h s0
  specialize h n l 1 (.one (by simp) d.le)
  simp only [one_mul, mul_one, mul_div_cancel₀ _ z.ne'] at h
  filter_upwards [h, V.full (η := s / n) (δ := (s / n) ^ 2 * δ) (by positivity) (by positivity)] with m h f using h (by linarith)

theorem stable (e : 0 < ε) (f : Filter ℝ := atTop) [V.Scales f] :
    ∃ δ > 0, ∀ θ ∈ Set.Ioc 0 δ, ∀ᶠ t in f, ∀ Z, V.Width Z (δ * t) → ∀ᶠ p in V.pads t, ∀ᶠ q in V.pads (θ * t),
    V.Controls ε p (q.1 * Z, q.2) := by
  obtain ⟨e, e0, e1, e2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧ e ≤ ε / 9 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  have small (a b : ℝ) (b0 : 0 < b) : ∃ δ > 0, (1 + δ * a) ^ 2 ≤ 1 + b :=
    (((show Continuous fun δ : ℝ => (1 + δ * a) ^ 2 by fun_prop).tendsto 0).eventually_le_const (by simpa)).exists_gt
  have le (n : ℕ) : e ^ n ≤ 1 := pow_le_one₀ e0.le (by linarith)
  obtain ⟨δ, d0, d⟩ := small (1 + 4 / e ^ 6) (e ^ 2 / 2) (by positivity)
  obtain ⟨r, r0, r1⟩ := small 1 (e ^ 4 / 4) (by positivity)
  refine ⟨δ, d0, fun θ ⟨θ0, θ1⟩ => ?_⟩
  obtain ⟨n, n0, a, b⟩ := ((eventually_gt_atTop 0).and ((V.eventually_pad_pow (ε := e ^ 4 / 2) (by positivity) r0 f).and
    (V.eventually_pad_pow (ε := e ^ 2) (by positivity) (mul_pos θ0 r0) f))).exists
  filter_upwards [V.scale_div r0 (a.and b), V.scale_pos f] with t ⟨a, b⟩ t0 Z z
  simp only [mul_assoc θ, mul_div_cancel₀ _ r0.ne'] at a b
  have w : 0 < t / r / n := by positivity
  have := V.pads_neBot w
  obtain ⟨m, ⟨om, -⟩, a, b, c⟩ := ((V.pad_over w).and (a.and (b.and (V.bound (σ := e ^ 4 / 8) (Λ := 2 * (t / r) ^ 2) n V.width_one t0 w
    (by positivity) (by linarith [le 4]) (by positivity))))).exists
  filter_upwards [V.pad_over t0, a, c, V.full (δ := e ^ 2 * t ^ 2) t0 (by positivity),
    V.bound (σ := e ^ 6 / 4) (Λ := 2 / e ^ 4 * t ^ 2) 1 z (mul_pos θ0 t0) t0 (by positivity) (by linarith [le 6]) (by positivity)]
    with p ⟨op, p0⟩ a c full few
  filter_upwards [V.pad_over (mul_pos θ0 t0), b, few] with q ⟨oq, q0⟩ b few N K Λ on k l
  have ov := oq.mul (V.width_over z)
  have u (x) : q.2 / p.2 * (p.2 * x) = q.2 * x := by field
  obtain ⟨X, ζ, x, z1, large, tame⟩ := Petridis.exists_large_tame (ρ := q.2 / p.2) (u := p.2 * t ^ 2) (v := p.2 * (t / r) ^ 2) (L := 2 / e ^ 4)
    V.polarised_const_rich op.top ov.top (om.pow n).top e0 e1 (by positivity) (by positivity) (by positivity) le_rfl (le_of_eq (by field)) (by linarith)
    (by
      grw [u, mul_left_comm _ q.2, show p.1 * (q.1 * Z) = q.1 * p.1 ^ 1 * Z by rw [pow_one]; ac_rfl, few, θ1]
      linear_combination (norm := (apply le_of_eq; field)) q.2 * t ^ 2 * d)
    (by
      grw [one_mul, u, show m.1 ^ n * (q.1 * Z) = q.1 * m.1 ^ n * Z by ac_rfl, ← Sys.hull_le_mul V.polarised_const_rich (oq.mul (om.pow n)).source (V.width_over z) (by positivity)]
      linarith)
    (by
      rw [mul_one] at c
      grw [mul_one, mul_left_comm 2, c, ← a]
      linear_combination (norm := (apply le_of_eq; field)) p.2 * (t / r) ^ 2 * r1)
  have h := tame.hull_le V.polarised_const_rich x op.top ov.top (by positivity) (by positivity) large on.top k (mul_nonneg q0.le l)
  rw [mul_comm N, mul_comm K] at h
  have s : 0 ≤ K.rank / (p.1 * N).rank * (q.1 * Z * K).hull V.const (q.2 * Λ) :=
    mul_nonneg (div_nonneg K.rank_nonneg (Sys.rank_nonneg _)) (Sys.hull_nonneg (by positivity))
  dsimp only
  generalize ((p.1 * N).size - K.size) / (p.1 * N).rank = c at h ⊢
  generalize K.rank / (p.1 * N).rank = σ at h s ⊢
  obtain i | i := le_total (c / p.2) Λ
  · linear_combination (norm := (apply le_of_eq; field)) h / q.2 + e * i + 9 * Λ * e2 + Λ * z1
  · linear_combination (norm := (apply le_of_eq; field)) ((ov.top.mul on).hull_le (mul_nonneg q0.le l) + s) / q.2 + i + Λ * ‹0 < ε›.le

end SteinbergRankThree.Hodge.Variety
