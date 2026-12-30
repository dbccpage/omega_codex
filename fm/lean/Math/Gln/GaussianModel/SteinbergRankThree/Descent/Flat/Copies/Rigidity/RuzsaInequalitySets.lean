import Gln.GaussianModel.SteinbergRankThree.Descent.Flat.Copies.Rigidity.Ruzsa
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.FixedSystems.NefClasses
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Padding.Additivity
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.SingleScale.Main

namespace SteinbergRankThree.Hodge.Ruzsa.Mean
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Variety

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {X : Sys Ω} {H : V.Cl} {w η ε δ : ℝ}

theorem exists_wide (add : V.IsAdditive) (x : V.Finite X) (w0 : 0 < w) (n : 0 < η) (e : 0 < ε) :
    ∃ M : Sys Ω, M.Over V.const V.field ∧ ∃ m > 0, (∀ᶠ p in V.pads w, (p.1 * X * M).hull V.const (p.2 * (m * (1 + ε) / ε)) ≤ p.2 * m * (1 + ε)) ∧
      ∀ᶠ q in V.pads η, q.2 * m * (1 - ε) ≤ (q.1 * M).hull V.const (q.2 * m) := by
  obtain ⟨σ, s0, s1, s2⟩ : ∃ σ > 0, σ ≤ 1 ∧ σ * ((1 + ε) / ε) ≤ ε / 4 :=
    ((eventually_le_nhds one_pos).and (((continuous_mul_const _).tendsto 0).eventually_le_const (by simpa))).exists_gt
  obtain ⟨C, c⟩ := Power.exists_narrow_pow x s0
  obtain ⟨-, G, g, cov⟩ : V.Narrow X C σ := by simpa using c 1
  obtain ⟨r, r0, r1⟩ : ∃ r > 0, (1 + r * (w + C / σ)) ^ 2 ≤ 1 + ε / 2 :=
    (((show Continuous fun r : ℝ => (1 + r * (w + C / σ)) ^ 2 by fun_prop).tendsto 0).eventually_le_const (by simpa)).exists_gt
  have z := inv_pos.2 r0
  have := V.pads_neBot z
  have := V.pads_neBot one_pos
  obtain ⟨M, ⟨o, -⟩, a, b⟩ := ((V.pad_over z).and ((add η n 1 one_pos _ z 0 1 (r⁻¹ ^ 2) (by positivity) (ε * r⁻¹ ^ 2) (by positivity)).and
    (V.bound (Λ := r⁻¹ ^ 2 * (1 + ε) / ε) 1 g w0 z s0 s1 (by positivity)))).exists
  refine ⟨M.1, o, r⁻¹ ^ 2, by positivity, ?_, ?_⟩
  · filter_upwards [b, V.pad_over w0] with p b ⟨op, p0⟩
    rw [pow_one, mul_right_comm] at b
    grw [((cov.mul_left op).mul_right o).hull_le (by positivity), b]
    linear_combination (norm := (apply le_of_eq; field)) p.2 * r⁻¹ ^ 2 * (r1 + 2 * s2)
  obtain ⟨_, a⟩ := a.exists
  filter_upwards [a, V.pad_over n] with q a ⟨_, q0⟩
  rw [pow_zero, mul_one, pow_one, min_eq_right (by gcongr; simp [n.le])] at a
  linear_combination (norm := (apply le_of_eq; field)) q.2 * (abs_le.1 a).1

theorem eventually_radius_le (sharp : V.IsSharp) (h : Nef H) (one : H ⬝ H = 1) (x : V.Finite X) (z : 0 < η) (d : 0 < δ) (n : ℕ) :
    ∀ᶠ q in V.pads η, radius (fun t => (q.1 * X).hull V.const (q.2 * t) / q.2) δ 0 n ≤ H ⬝ V.cls (q.1 * X) + 2 * δ := by
  obtain ⟨s, c, Λ, c0, l, root, eq⟩ := exists_line d n
  filter_upwards [sharp.sum_hull_le x z d c0 l root] with q a
  have b := h.sqrt_mul_le (nef_cls (q.1 * X))
  rw [one, Real.sqrt_one] at b
  rw [eq _ (by simp)]
  linarith

end SteinbergRankThree.Hodge.Ruzsa.Mean
