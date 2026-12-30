import Gln.GaussianModel.SteinbergRankThree.Descent.BaseChange.Defs
import Gln.GaussianModel.SteinbergRankThree.Surface.Uniqueness.WidthAdditivity

namespace SteinbergRankThree.Descent.Base
open GaussianFoundations GaussianFoundations.Galois Maass Hodge Hodge.Variety Filter Topology Hulls

theorem hull_mul_le_of_fills {Ω : Lin} [Tensor Ω] [Complete Ω] {k F : SubField Ω} {Z R M : Sys Ω} {u c Λ : ℝ} (rich : k.Rich) (i : Sys.Incl k 0 Z R)
    (z : Z.Over k F) (r : R.Over k F) (m : M.Over k F) (u0 : 0 < u) (l : 0 ≤ Λ) (h : R.hull k (2 * u) ≤ Z.hull k u + c) :
    (R * M).hull k Λ ≤ (Z * M).hull k Λ + c * (Λ / u + M.size / M.rank) := by
  obtain ⟨Q, C, A', N, A, q, q0, e, rfl, le, d, g⟩ := i
  obtain ⟨n, -, p⟩ := Sys.over_sys.1 r
  have o := Sys.over_const (F := k) q q0
  have kc : k C := Sys.source_mem_sys.1 (e ▸ Sys.source_mem_mul z.source o.source)
  rw [zero_mul] at d g
  replace d := dist_le_zero.1 d
  have ec : exc C A' = exc N A := by
    rw [← excess_self_inf₃, d, excess_self_inf₃]
    rw [sup_comm, exc_sup_eq_sub_of_le le] at g
    exact le_antisymm (by gcongr) (by linarith)
  have H {M : Sys Ω} (m : M.Over k F) {Λ} (l : 0 ≤ Λ) : (sys C A * M).raw k Λ = exc N A * M.rank * (Z * M).hull k Λ := by
    rw [← Sys.unnormalizedHull_mul_congr kc m.source l d, ← Sys.hull_mul_const rich (z.mul m).source o l, mul_right_comm Z, ← e,
      ← Sys.rank_mul_hull (Sys.source_mem_mul (Sys.source_mem_sys.2 kc) m.source) l]
    simp [ec]
  obtain ⟨_, s, min, -⟩ := Sys.exists_minimiser r.source (Λ := 2 * u) (by positivity)
  obtain ⟨J, kj, lj, rfl⟩ := Sys.isSub_sys_iff.1 s
  have small : exc N (C ⊔ J) + u * exc J A ≤ exc N A * c := by
    have a := H .one u0.le
    rw [r.raw_eq_rank_mul_hull] at min
    simp only [mul_one, Sys.raw_sys_eq_unnormalisedHull, Sys.rank_one, Sys.rank_sys, Sys.size_sys] at a min
    have b := exc_sup_eq_sub_of_le le J
    rw [sup_comm, excess_of_ge₂ lj] at b
    linarith [rawHull_le (N := C) (A := A) u0.le kj, mul_le_mul_of_nonneg_left h p.le]
  have a := Sys.raw_mul_le_add_excess (k := k) l N (C ⊔ J) A M
  have b : (sys (C ⊔ J) A * M).raw k Λ ≤ (sys C A * M).raw k Λ + (sys J A * M).raw k Λ := by
    obtain ⟨P, E, S, oc, oa, oj, -, op, oe, rfl⟩ := M.exists_apart₄ C A J A
    rw [sys_mul (Class.sup _ oc oj) oa op oe, sys_mul oc oa op oe, sys_mul oj oa op oe]
    simp only [Sys.raw_sys_eq_unnormalisedHull]
    rw [Indep.sup_inf ⟨S, oc, op⟩ ⟨S, oj, op⟩]
    exact unnormalisedHull_sup_le l ..
  have j := Sys.raw_le_mul_rank (Sys.source_mem_mul s.source m.source) l
  rw [H m l] at b
  rw [(r.mul m).raw_eq_rank_mul_hull] at a
  simp only [Sys.rank_mul, Sys.rank_sys] at a j
  have m0 := m.pos
  have s0 : 0 ≤ M.size := rk_nonneg _
  have x : exc J A ≤ exc N A * c / u := by rw [le_div_iff₀' u0]; linarith [exc_nonneg N (C ⊔ J)]
  have y : exc N (C ⊔ J) ≤ exc N A * c := by linarith [mul_nonneg u0.le (exc_nonneg J A)]
  refine le_of_mul_le_mul_left ?_ (mul_pos p m0)
  grw [a, b, j, x, y]
  exact le_of_eq (by field)

variable {G : HaarGroup} (B : Base G) {X : Sys B.Ω} {ε η s w : ℝ}

theorem eventually_hull_le (x : B.V.Width X w) (n : 0 < η) (e : 0 < ε) {Λ : ℝ} (l : 0 ≤ Λ) :
    ∀ᶠ p in B.V.pads η, (p.1 * X).hull B.V.const (p.2 * Λ) ≤ p.2 * ((η + w) ^ 2 + ε) := B.v.tower.eventually_pads.2 fun T m t => by
  filter_upwards [Surface.Var.Width.hull_le B.v.tower.small n x (ε := ε / (1 + Λ)) (by positivity), Level.thin_ne_zero _] with β h z
  rw [one_div_mul_eq_div, one_div_mul_eq_div, le_div_iff₀' (Divisor.area_pos.2 z)]
  exact (h T m t Λ l).trans_eq (by field)

theorem eventually_le_hull (s0 : 0 < s) (n : 0 < η) (e : 0 < ε) :
    ∀ᶠ m in B.V.pads s, ∀ᶠ q in B.V.pads η, q.2 * s ^ 2 * (1 - ε) ≤ (q.1 * m.1).hull B.V.const (q.2 * s ^ 2) := by
  have a : B.V.IsAdditive := B.v.isAdditive B.v.tower.small
  have := B.V.pads_neBot s0
  obtain ⟨_, h⟩ := (a η n s s0 s s0 1 0 (s ^ 2) (by positivity) (s ^ 2 * ε) (by positivity)).exists
  refine h.mono fun m h => ?_
  filter_upwards [h, B.V.pad_over n] with q h ⟨_, p⟩
  rw [pow_one, pow_zero, mul_one, min_eq_right (by push_cast; nlinarith)] at h
  rw [mul_assoc, ← le_div_iff₀' p]
  linarith [(abs_le.1 h).1]

theorem eventually_width (l : s < w) : ∀ᶠ m in B.V.pads s, B.V.Width m.1 w := B.v.tower.eventually_pads.2 fun T m t => by
  filter_upwards [B.v.tower.thin_fits m, (B.v.tower.tendsto_width s).eventually_le_const l] with α f h using f.width.mono (t ▸ h)

theorem exists_control (e : 0 < ε) : ∃ δ > 0, ∀ t > 0, ∀ η ∈ Set.Ioc 0 (δ * t), ∀ θ ∈ Set.Ioc 0 (δ * t), ∀ R Z, B.V.Width R ((1 + δ) * t) →
    B.V.Width Z (δ * t) → ∀ᶠ p in B.V.pads η, (1 - δ) * (p.2 * t ^ 2) ≤ (p.1 * R).hull B.V.const (p.2 * t ^ 2) → ∀ᶠ q in B.V.pads θ,
      ∀ N : Sys B.Ω, N.Over B.V.const B.V.field → ∀ Λ ≥ 0,
        (q.1 * Z * N).hull B.V.const (q.2 * Λ) / q.2 ≤ (p.1 * R * N).hull B.V.const (p.2 * Λ) / p.2 + ε * Λ := by
  obtain ⟨e, e0, e1, e2⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ 1 / 2 ∧ e ≤ ε / 9 := ⟨_, by positivity, min_le_left .., min_le_right ..⟩
  have small (a b : ℝ) (b0 : 0 < b) : ∃ δ > 0, (1 + δ * a) ^ 2 ≤ 1 + b :=
    (((show Continuous fun δ : ℝ => (1 + δ * a) ^ 2 by fun_prop).tendsto 0).eventually_le_const (by simpa)).exists_gt
  obtain ⟨δ, d0, d⟩ := small 5 (e ^ 2 / 2) (by positivity)
  obtain ⟨r, r0, r1⟩ := small (2 + 2 * δ) (e ^ 4 / 4) (by positivity)
  refine ⟨δ, d0, fun t t0 η ⟨η0, η1⟩ θ ⟨θ0, θ1⟩ R Z wr z => ?_⟩
  have w : 0 < t / r := by positivity
  have := B.V.pads_neBot w
  obtain ⟨m, wm, a, b⟩ := ((B.eventually_width (lt_add_of_pos_right _ t0)).and ((B.eventually_le_hull (ε := e ^ 4 / 2) w η0 (by positivity)).and
    (B.eventually_le_hull (ε := e ^ 2) w θ0 (by positivity)))).exists
  have om := B.V.width_over wm
  filter_upwards [B.V.pad_over η0, a, B.eventually_width (w := 2 * δ * t) (s := η) (by linarith),
    B.eventually_hull_le (B.V.width_mul wr wm) η0 (ε := e ^ 4 / 4 * (t / r) ^ 2) (Λ := 2 * (t / r) ^ 2) (by positivity) (by positivity)]
    with p ⟨op, p0⟩ a wp c full
  filter_upwards [B.V.pad_over θ0, b, B.eventually_hull_le (B.V.width_mul (B.V.width_mul wp wr) z) θ0 (ε := e ^ 2 / 2 * t ^ 2)
    (Λ := 2 / e ^ 4 * t ^ 2) (by positivity) (by positivity)] with q ⟨oq, q0⟩ b few N on Λ l
  have ot := op.mul (B.V.width_over wr)
  have ov := oq.mul (B.V.width_over z)
  refine Controls.hull_le (p := (_, p.2)) (q := (_, q.2)) (fun N K Λ on k l => ?_) ⟨ot, p0⟩ ⟨ov, q0⟩ on.source l ‹0 < ε›.le
  have u (x) : q.2 / p.2 * (p.2 * x) = q.2 * x := by field
  obtain ⟨X, ζ, x, z1, large, tame⟩ := Petridis.exists_large_tame (ρ := q.2 / p.2) (u := p.2 * t ^ 2) (v := p.2 * (t / r) ^ 2) (L := 2 / e ^ 4)
    B.V.polarised_const_rich ot.top ov.top om.top e0 e1 (by positivity) (by positivity) (by positivity) le_rfl (le_of_eq (by field))
    (le_trans (by gcongr; nlinarith only [d, d0]) full)
    (by
      grw [u, mul_left_comm _ q.2, mul_left_comm _ q.1, few, θ1]
      linear_combination (norm := (apply le_of_eq; field)) q.2 * t ^ 2 * d)
    (by
      grw [one_mul, u, show m.1 * (q.1 * Z) = q.1 * m.1 * Z by ac_rfl, ← Sys.hull_le_mul B.V.polarised_const_rich (oq.mul om).source (B.V.width_over z) (by positivity)]
      linarith)
    (by
      grw [mul_one, mul_left_comm 2, mul_assoc p.1, c, mul_comm R, ← mul_assoc p.1,
        ← Sys.hull_le_mul B.V.polarised_const_rich (op.mul om).source (B.V.width_over wr) (by positivity), ← a, η1]
      linear_combination (norm := (apply le_of_eq; field)) p.2 * (t / r) ^ 2 * r1)
  have h := tame.hull_le B.V.polarised_const_rich x ot.top ov.top (by positivity) (by positivity) large on.top k (mul_nonneg q0.le l)
  rw [mul_comm N, mul_comm K] at h
  have s : 0 ≤ K.rank / (p.1 * R * N).rank * (q.1 * Z * K).hull B.V.const (q.2 * Λ) :=
    mul_nonneg (div_nonneg K.rank_nonneg (Sys.rank_nonneg _)) (Sys.hull_nonneg (by positivity))
  dsimp only
  generalize ((p.1 * R * N).size - K.size) / (p.1 * R * N).rank = c at h ⊢
  generalize K.rank / (p.1 * R * N).rank = σ at h s ⊢
  obtain i | i := le_total (c / p.2) Λ
  · linear_combination (norm := (apply le_of_eq; field)) h / q.2 + e * i + 9 * Λ * e2 + Λ * z1
  · linear_combination (norm := (apply le_of_eq; field)) ((ov.top.mul on).hull_le (mul_nonneg q0.le l) + s) / q.2 + i + Λ * ‹0 < ε›.le

end SteinbergRankThree.Descent.Base
