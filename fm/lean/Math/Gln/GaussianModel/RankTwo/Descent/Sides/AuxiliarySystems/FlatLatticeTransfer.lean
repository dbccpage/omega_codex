import Gln.GaussianModel.RankTwo.Heights.GaussPoints.FrameComparison
import Gln.GaussianModel.MaassForms.Variety.Degree.Family

namespace RankTwoForms.Points.Pads
open GaussianFoundations GaussianFoundations.Galois Maass Samp Filter Topology Heights.Gauss

theorem exists_jensen {η : ℝ} (e : 0 < η) (e1 : η ≤ 1 / 4) : ∃ r ∈ Set.Ioo (0 : ℝ) 1, ∃ δ > 0, ∃ C ≥ 1, ∀ g h : ℝ → ℝ, (∀ t ∈ Set.Icc 0 C, g t ∈ Set.Icc 0 (1 + δ) ∧ h t ∈ Set.Icc 0 (1 + δ)) →
    ∃ u ∈ Set.Ioc 0 C, u⁻¹ ≤ C ∧ ∀ σ ∈ Set.Icc 0 1, (1 - r) * ((1 - σ) * u⁻¹ + σ * u) ≤ g u⁻¹ - g (r * u⁻¹) + (h u - h (r * u)) + 2 * C * δ →
      1 - 3 * η ≤ u ∧ u ≤ 1 ∧ 1 - η ≤ σ := by
  obtain ⟨r, lo, r1⟩ := exists_between (max_lt (sub_lt_self 1 e) (sub_lt_self 1 (pow_pos e 3)))
  rw [max_lt_iff] at lo
  have r0 : 0 < r := by linarith
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (half_pos (sub_pos.2 lo.2)) r1
  obtain ⟨δ, d0, d⟩ := Degree.exists_small (fun δ => r ^ n + δ + n * (2 * (r ^ n)⁻¹ * δ)) (b := (r - (1 - η ^ 3)) / 2) (by simpa)
  have le1 (k) : r ^ k ≤ 1 := pow_le_one₀ r0.le r1.le
  have ge1 (k) : 1 ≤ (r ^ k)⁻¹ := (one_le_inv₀ (pow_pos r0 k)).2 (le1 k)
  refine ⟨r, ⟨r0, r1⟩, δ, d0, _, ge1 n, fun g h b => ?_⟩
  by_contra! c
  have key (k) (l : k ≤ n) : (1 + r) * (1 - r ^ k) + η ^ 2 * (1 - η - max (1 - 2 * η) (min (1 - η) (r ^ k))) ≤
      g (r ^ k)⁻¹ - g (r ^ k) + (h (r * (r ^ k)⁻¹) - h (r * r ^ k)) + k * (4 * (r ^ n)⁻¹ * δ) := by
    induction k with
    | zero => simp [e.le, show 1 - 2 * η ≤ 1 - η by linarith]
    | succ k ih =>
    have mono {j} (l : j ≤ n) : (r ^ j)⁻¹ ≤ (r ^ n)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_of_le_one r0.le r1.le l)
    obtain ⟨σ, m, A, -⟩ := c (r ^ k)⁻¹ ⟨by positivity, mono (by omega)⟩ (by simpa using (le1 k).trans (ge1 n))
    obtain ⟨σ', m', B, bad⟩ := c (r ^ (k + 1)) ⟨by positivity, (le1 _).trans (ge1 n)⟩ (mono l)
    have gain : η ^ 2 * (max (1 - 2 * η) (min (1 - η) (r ^ k)) - max (1 - 2 * η) (min (1 - η) (r ^ (k + 1)))) ≤ (1 - σ') * ((r ^ (k + 1))⁻¹ - r ^ (k + 1)) * (1 - r) := by
      have step : r ^ (k + 1) ≤ r ^ k ∧ r ^ k ≤ r ^ (k + 1) + (1 - r) := by rw [pow_succ]; constructor <;> nlinarith [le1 k, pow_pos r0 k]
      have a := ge1 (k + 1)
      have a' := le1 (k + 1)
      generalize r ^ k = u, r ^ (k + 1) = v at step a a' bad
      by_cases i : 1 - 3 * η ≤ v ∧ v ≤ 1 - η
      · have := bad i.1 a'
        rw [sq]; exact mul_le_mul_of_nonneg (mul_le_mul_of_nonneg (by linarith) (by linarith) e.le (by linarith)) (by clear * - step r1; grind) (by positivity) (by linarith)
      · rw [show max (1 - 2 * η) (min (1 - η) u) = max (1 - 2 * η) (min (1 - η) v) by have := lo.1; clear * - step i this e; grind, sub_self, mul_zero]
        exact mul_nonneg (mul_nonneg (by linarith [m'.2]) (by linarith)) (by linarith)
    rw [show r * (r ^ (k + 1))⁻¹ = (r ^ k)⁻¹ by field_simp; ring] at B ⊢
    simp only [inv_inv, pow_succ' r, Nat.cast_succ] at A B gain ⊢
    linarith [ih (by omega), mul_nonneg (mul_nonneg m.1 (sub_pos.2 r1).le) (sub_nonneg.2 ((le1 k).trans (ge1 k)))]
  have key := key n le_rfl
  have : η ^ 3 ≤ η := pow_le_of_le_one e.le (by linarith) (by simp)
  rw [max_eq_left (min_le_of_right_le (by linarith))] at key
  have p := pow_pos r0 n
  have q := mul_le_of_le_one_left p.le r1.le
  linarith [(b _ ⟨by positivity, le_rfl⟩).1.2, (b _ ⟨p.le, (le1 n).trans (ge1 n)⟩).1.1, (b (r * (r ^ n)⁻¹) ⟨by positivity, mul_le_of_le_one_left (by positivity) r1.le⟩).2.2,
    (b (r * r ^ n) ⟨by positivity, q.trans ((le1 n).trans (ge1 n))⟩).2.1]

variable {K : Lin} [Tensor K] [Complete K] [IsRich K] {P : Type} (w : Weight P) {F L Z : Samp K P} {x y η Λ : ℝ}

variable {w} in
theorem le_hull_sub_mul (l : L.RankLE w x) (i : F.IsSub L) (z : Z.RankGE w y) (p : 0 ≤ Λ := by positivity) :
    Λ * (y * w F.rank) - x * Z.deficit w Λ ≤ (F * Z).hull w Λ := by
  have a := (l.sub i).deficit_mul_le Z p
  have b : (w fun z => y * F.rank z) ≤ w fun z => (F * Z).rank z + (y - Z.rank z)⁺ := w.mono fun z => by
    rw [rank_mul]; nlinarith [le_posPart (y - Z.rank z), posPart_nonneg (y - Z.rank z), F.rank_nonneg z, F.rank_le_one z]
  rw [Weight.map_add, Weight.const_mul, show (w fun z => (y - Z.rank z)⁺) = 0 from z] at b
  rw [deficit] at a
  linear_combination a + Λ * b

theorem exists_transfer [w.IsMean] (e : 0 < η) (e1 : η ≤ 1 / 4) : ∃ δ > 0, ∃ C ≥ 1, ∀ {L B W : Samp K P} {x y v s μ ν : ℝ}, L.HasRank w x → B.HasRank w y → W.HasRank w v →
    0 < x → 0 < y → 0 < v → 0 < s → 0 < μ → 0 < ν → (1 - δ) * (μ * x) ≤ L.hull w μ → (B * W).deficit w (s * ν) ≤ δ * (s * ν * (y * v)) →
    (L * B).hull w (s * ν) ≤ (1 + δ) * (s * y * (μ * x)) → (L * W).hull w (C * ν) ≤ (1 + δ) * (ν * (x * v)) →
    ∀ {N n Λ}, N.HasRank w n → 0 ≤ n → Λ ∈ Set.Icc 0 ν → (L * N).deficit w Λ ≤ x * (4 * η * Λ * n + (B * N).deficit w (s * Λ) / (s * y)) := by
  obtain ⟨r, ⟨r0, r1⟩, δ, d0, C, C1, jensen⟩ := exists_jensen e e1
  refine ⟨δ, d0, C, C1, fun {L B W x y v s μ ν} l b k x0 y0 v0 s0 m0 n0 flat bw lb lw N n Λ kn n0' price => ?_⟩
  have (t : ℝ) (p : 0 ≤ t) := exists_ratio L b (s * t) (s * ν)
  choose! F sub min grow using this
  let g (t) := (F t * B).hull w (s * ν) + s * t * y * (L.size - (F t).size)
  have low {u N n Λ} (u0 : 0 < u) (k : N.HasRank w n) (price : Λ ∈ Set.Icc 0 ν) :
      u * (Λ * n * w (F u⁻¹).rank - x * ((B * N).deficit w (s * Λ) / (s * y))) ≤ (F u⁻¹ * N).hull w (u * Λ) := by
    have ⟨l0, l1⟩ := price
    have e : s * u⁻¹ * (u * Λ) = s * Λ := by field_simp
    have := grow u⁻¹ (by positivity) N (u * Λ) (by positivity) (by grw [e, l1])
    grw [e, ← le_hull_sub_mul l.le (sub u⁻¹ (by positivity)) (b.mul k).ge, ← div_le_iff₀' (by positivity)] at this
    refine le_of_eq_of_le ?_ this; field_simp
  obtain ⟨u, ⟨u0, u1⟩, u2, h⟩ := jensen (fun t => g t / (s * y * (μ * x))) (fun t => (L * W).hull w (t * ν) / (ν * (x * v))) fun t ⟨t0, t1⟩ => by
    have := sub_nonneg.2 (sub t t0).size_le
    refine ⟨⟨div_nonneg (add_nonneg (hull_nonneg ..) (by positivity)) (by positivity), (div_le_iff₀ (by positivity)).2 (by dsimp only [g]; linarith [min t t0 L (.refl L)])⟩,
      div_nonneg (hull_nonneg ..) (by positivity), (div_le_iff₀ (by positivity)).2 (by grw [t1, lw])⟩
  have t0 := (inv_pos.2 u0).le
  have i := sub _ t0
  obtain ⟨σ, share⟩ : ∃ σ, w (F u⁻¹).rank = σ * x := ⟨_, (div_mul_cancel₀ _ x0.ne').symm⟩
  have σ0 : 0 ≤ σ := nonneg_of_mul_nonneg_left (share ▸ w.nonneg (by simp)) x0
  have σ1 : σ ≤ 1 := le_of_mul_le_mul_right (by simpa [share] using (l.le.sub i).mean_le) x0
  have A : (1 - r) * u⁻¹ * (1 - σ - δ) ≤ (g u⁻¹ - g (r * u⁻¹)) / (s * y * (μ * x)) := by
    have := flat.trans (i.hull_le_add w)
    grw [hull_le_mul, share] at this
    rw [le_div_iff₀ (by positivity)]; dsimp only [g]
    have r1 := sub_pos.2 r1
    linear_combination min (r * u⁻¹) (by positivity) _ i + (1 - r) * u⁻¹ * s * y * this
  have D : (1 - r) * u * σ - u * δ ≤ ((L * W).hull w (u * ν) - (L * W).hull w (r * u * ν)) / (ν * (x * v)) := by
    have a := low u0 k ⟨n0.le, le_rfl⟩
    have c : (B * W).deficit w (s * ν) / (s * y) ≤ δ * ν * v := by rw [div_le_iff₀ (by positivity)]; linarith
    have d : w (F u⁻¹ * W).rank ≤ w fun z => v * (F u⁻¹).rank z + (W.rank z - v)⁺ := w.mono fun z => by
      rw [rank_mul]; nlinarith [le_posPart (W.rank z - v), posPart_nonneg (W.rank z - v), (F u⁻¹).rank_nonneg z, (F u⁻¹).rank_le_one z]
    rw [Weight.map_add, Weight.const_mul, show (w fun z => (W.rank z - v)⁺) = 0 from k.le] at d
    grw [c, share] at a
    grw [le_div_iff₀ (by positivity), ← hull_sub_le (i.mul_right W) w (by gcongr; exact mul_le_of_le_one_left u0.le r1.le), ← a, hull_le_mul, d, share]; linarith
  have ⟨lo, hi, big⟩ := h σ ⟨σ0, σ1⟩ (by
    simp only [← sub_div]; linear_combination A + D + δ * (u1 + u2) + (by positivity : 0 ≤ r * u⁻¹ * δ))
  have Λ0 := price.1
  have a := (low u0 kn price).trans (((i.mul_right N).hull_le w).trans (hull_mono _ w (mul_le_of_le_one_left Λ0 hi)))
  have c : 0 ≤ (B * N).deficit w (s * Λ) / (s * y) := div_nonneg (by simp) (by positivity)
  have d : 1 - 4 * η ≤ u * σ := by clear * - lo big e e1; nlinarith
  rw [deficit, (l.mul kn).mean_eq, show w.mass = 1 by simp]
  rw [share] at a
  linear_combination a + Λ * n * x * d + x * mul_le_mul_of_nonneg_left hi c

end RankTwoForms.Points.Pads
