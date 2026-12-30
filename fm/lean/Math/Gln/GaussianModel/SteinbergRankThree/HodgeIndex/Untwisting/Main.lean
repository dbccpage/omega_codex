import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Untwisting.LongCuts

namespace SteinbergRankThree.Hodge.Variety
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Untwist
open RankTwoForms.Slopes (small exists_small)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] {V : Variety Ω} {ξ α β : V.Cl} {X Z : Sys Ω} {c r y δ ε Λ : ℝ}

private theorem exists_whole (c0 : 0 < c) (r0 : 0 < r) (count : c * ((α + r • β) ⬝ (α + r • β)) < r * (α ⬝ α)) : ∃ a b t : ℕ, 0 < a ∧ 0 < b ∧ 0 < t ∧ c * a ≤ b ∧
    b * (((a : ℝ) • α + (t : ℝ) • β) ⬝ ((a : ℝ) • α + (t : ℝ) • β)) < t * (((a : ℝ) • α) ⬝ ((a : ℝ) • α)) := by
  have t {c : ℝ} (p : 0 < c) := (tendsto_nat_ceil_mul_div_atTop p.le).comp tendsto_natCast_atTop_atTop
  obtain ⟨a, a0, lt⟩ := ((eventually_gt_atTop 0).and (((t c0).prodMk_nhds (t r0)).eventually (ContinuousAt.eventually_lt
    (f := fun p : ℝ × ℝ => p.1 * ((α + p.2 • β) ⬝ (α + p.2 • β))) (g := fun p => p.2 * (α ⬝ α)) (by fun_prop) (by fun_prop) count))).exists
  refine ⟨a, ⌈c * a⌉₊, ⌈r * a⌉₊, a0, by positivity, by positivity, Nat.le_ceil _, ?_⟩
  simp only [Function.comp, dot_add, add_dot, dot_smul, smul_dot] at lt ⊢
  linear_combination (norm := (apply le_of_eq; field)) (a : ℝ) ^ 3 * lt

theorem Steady.frequently_raisesSlopes_quotient (s : Steady ξ) (n : Nef ξ) (x : V.Finite X) (z : V.Finite Z) (big : 0 < V.cls Z ⬝ V.cls Z) (c0 : 0 < c) (r0 : 0 < r)
    (count : c * ((V.cls X + r • V.cls Z) ⬝ (V.cls X + r • V.cls Z)) < r * (V.cls X ⬝ V.cls X)) (lt : y < c * (ξ ⬝ V.cls Z) + ε) (l : 0 ≤ Λ) (e : 0 < ε)
    (d : 0 < δ) : ∃ᶠ m : ℕ in atTop, ∃ O, V.Finite O ∧ ‖V.cls O‖ ≤ δ * m ∧ ∀ P, V.Finite P →
      ∃ M A A', sys M A = P * O * X ^ m ∧ V.Completes ξ M A A' ∧ RaisesSlopes ξ A' (m * y) (m * Λ) (3 * (m * ε)) := by
  obtain ⟨a, b, t, a0, b0, t0, ratio, count⟩ := exists_whole c0 r0 count
  obtain ⟨𝓕, u, W, G, _, unit, w, k, g, tame, serre⟩ := exists_serre z big ξ
  obtain ⟨C, C0, bound⟩ := Untwist.exists_norm_le z unit tame
  obtain ⟨θ, θ0, θ1, error⟩ := exists_small ((small (·) one_half_pos).and (small (ε := a * ε) ((4 * (‖ξ‖ * C * b) + 8 * (a * Λ)) * ·)))
  obtain ⟨q, q0, long⟩ := ((eventually_gt_atTop 0).and
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (r := δ * a) (by positivity)).eventually_ge_atTop (C * b))).exists
  obtain ⟨j, j0, has⟩ := ((eventually_gt_atTop 0).and (eventually_has z big unit w g.rational.over serre (x.pow a) t0 q0 θ0 (cls_pow x a ▸ count))).exists
  obtain ⟨i, eq⟩ := Nat.exists_eq_add_one.2 (show 0 < b * (q * j) by positivity)
  have h := Exact.meets unit n w k z big i
  obtain ⟨P, p, cut⟩ := generates_of_has z big unit (eq ▸ has) h.rational (((rational_unit unit (x.pow a)).pow _).mul (g.pow _).rational) (by linarith)
  obtain ⟨Q, o, full⟩ := generates_of_has z big unit (by simpa using serre.pow ⟨w.over, w.size⟩ (i + 1)) h.rational (g.pow (i + 1)).rational one_pos
  have inside {P Y} (p : Riemann.Thin 𝓕 P) (y : Inside 𝓕 u ξ Y) := (Exact.thin unit p).inside.mul ((Exact.pow unit z).inside.mul y)
  replace eq : (i + 1 : ℝ) = b * (q * j) := mod_cast eq.symm
  have pos : (0 : ℝ) < 2 ^ (i + 1) - 1 := sub_pos.2 (one_lt_pow₀ one_lt_two i.succ_ne_zero)
  have := n.dot_nonneg (nef_cls Z)
  have main := h.eventually_raisesSlopes_quotient (v := ‖ξ‖ * (C * (i + 1))) (y := a * q * j * y) (Λ := a * q * j * Λ) (ε := a * q * j * ε) s n
    (k.size.mono fun _ h => rank_meets_eq h i) (inside o (g.pow (i + 1))) (by rwa [one_mul] at full)
    ((bound Q o _ i.succ_pos).mono fun _ h => (le_abs_self _).trans ((abs_dot_le ..).trans (by rw [mul_assoc ‖ξ‖]; gcongr; simpa using h.2)))
    (inside p (((Exact.pow unit (x.pow a)).inside.pow _).mul (g.pow _))) cut (by positivity) (by positivity) θ0 (by positivity)
    (by rw [dot_smul, eq]; linear_combination (norm := (apply le_of_eq; field)) (q * j / 2 ^ (i + 1) : ℝ) * ((a : ℝ) * lt + ξ ⬝ V.cls Z * ratio))
    (by rw [eq]; linear_combination (q * j : ℝ) * error)
  refine ((tendsto_natCast_atTop_iff.1 (𝓕.large.congr unit)).const_mul_atTop' (r := a * (q * j)) (by positivity)).frequently (Eventually.frequently ?_)
  filter_upwards [main, bound P p (b * j) (by positivity)] with m main ⟨f, le⟩
  push_cast [← unit] at le ⊢
  have := 𝓕.unit_pos m
  refine ⟨_, f, by linear_combination le + j * 𝓕.unit m * long, fun R r => ?_⟩
  obtain ⟨M, A, A', eq, c, v⟩ := main R r
  refine ⟨M, A, A', eq.trans ?_, c, by convert v using 1 <;> ring⟩
  simp only [Pi.mul_apply, Pi.pow_apply, ← pow_mul]
  ac_rfl

end SteinbergRankThree.Hodge.Variety
