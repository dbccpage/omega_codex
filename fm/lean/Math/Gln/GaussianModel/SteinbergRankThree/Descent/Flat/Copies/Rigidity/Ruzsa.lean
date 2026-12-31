import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.Ruzsa
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.Volume.HullLimitsPrice

namespace SteinbergRankThree.Hodge.Ruzsa.Mean
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Maass.Sys Maass.Petridis Finset

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {k : SubField Ω} {Y M S : Sys Ω} {κ κ' m ε L δ w s θ d u v Λ : ℝ} {h g : ℝ → ℝ}

def Bounds (h g : ℝ → ℝ) (ε : ℝ) : Prop := ∃ D r σ : ℝ → ℝ, D 0 = 0 ∧ r 0 ≤ 1 + ε ∧ ∀ t ≥ 0, 0 ≤ D t ∧ 0 ≤ r t ∧
  (∀ t' ≥ 0, D t + t * r t ≤ D t' + t * r t') ∧ (∀ Λ ≥ 0, h Λ ≤ D t + Λ * σ t) ∧ ∀ t' ∈ Set.Ico 0 t, (t - t') * σ t ≤ g t - g t' + 2 * ε * t

theorem bounds (rich : k.Rich) (y : Y.Over k ⊤) (o : M.Over k ⊤) (s : S.Over k ⊤) (k0 : 0 < κ) (k1 : 0 < κ') (m0 : 0 < m) (e : 0 ≤ ε) (l : 0 < L)
    (big : κ * m * (1 + ε) ≤ ε * L) (hi : (Y * M).hull k L ≤ κ * m * (1 + ε)) (lo : κ' * m * (1 - ε) ≤ (S * M).hull k (κ' * m)) :
    Bounds (fun Λ => Y.hull k (κ * Λ) / κ) (fun t => (S * Y).hull k (κ' * t) / κ') ε := by
  have y0 := y.pos
  have := o.pos
  have := s.pos
  obtain ⟨X, r, z, hz, x0, h⟩ := exists_chain rich y o l.le
  replace hi : (Y * M).raw k L ≤ Y.rank * M.rank * (κ * m * (1 + ε)) := by rw [(y.mul o).raw_eq_rank_mul_hull, rank_mul]; gcongr
  replace hz : z ≤ Y.rank * M.rank * ε :=
    le_of_mul_le_mul_left (by linear_combination hz 0 le_rfl - (Y * M).auxiliaryMap_zero k + hi + Y.rank * M.rank * big) l
  refine ⟨fun t => (Y.size - (X (t / (m * M.rank))).size) / (κ * Y.rank), fun t => r (t / (m * M.rank)) / (κ * m * Y.rank * M.rank),
    fun t => (X (t / (m * M.rank))).rank / Y.rank, by simp [x0], ?_, fun t (t0 : 0 ≤ t) => ?_⟩ <;> dsimp only
  · have a := (h 0 le_rfl).2.1.2
    rw [x0] at a
    rw [zero_div, div_le_iff₀ (by positivity)]; linarith
  obtain ⟨x, ⟨r0, -⟩, tame, best⟩ := h (t / (m * M.rank)) (by positivity)
  generalize X (t / (m * M.rank)) = Z at *
  refine ⟨div_nonneg (sub_nonneg.2 x.size_le) (by positivity), by positivity, fun t' (_ : 0 ≤ t') => ?_, fun Λ l => ?_, fun t' ⟨a, b⟩ => ?_⟩
  · linear_combination (norm := (apply le_of_eq; field)) best (t' / (m * M.rank)) (by positivity) / (κ * Y.rank)
  · linear_combination (norm := (apply le_of_eq; field)) (x.cost_raw_le_size_sub_add_mul_rank (mul_nonneg k0.le l) - y.raw_eq_rank_mul_hull (κ * Λ)) / (κ * Y.rank)
  have t0 := a.trans_lt b
  have v : 0 ≤ κ' * m := by positivity
  have xs := x.mul_right s.source
  obtain ⟨K, sub, eq, -⟩ := exists_minimiser xs.source (Λ := κ' * t) (by positivity)
  have tame : Tame k M (z / M.rank * M.rank) (m / t * M.rank) Z := by convert tame (by positivity) using 1 <;> field
  have h₁ := tame.le rich x.source o s sub v
  have h₂ := xs.unnormalisedHull_sub_le (y.mul s).source (mul_nonneg k1.le a) (Λ' := κ' * t) (by gcongr)
  have h₃ := raw_le_mul_rank xs.source (mul_nonneg k1.le a)
  have := Z.rank_nonneg
  have := K.rank_nonneg
  grw [← lo, hull_le (source_mem_mul sub.source o.source) v] at h₁
  simp only [mul_comm Y S, (s.mul y).raw_eq_rank_mul_hull, rank_mul] at h₂ h₃
  linear_combination (norm := (apply le_of_eq; field)) (t / m * h₁ + h₂ + h₃ - eq) / (κ' * S.rank * Y.rank) + ε * t / Y.rank * x.rank_le +
    t * hz / (Y.rank * M.rank)

noncomputable def weight (δ : ℝ) (i : ℕ) : ℝ := 1 / ((i + 1) * δ) ^ 2 - 1 / ((i + 1 + 1) * δ) ^ 2

theorem weight_pos (z : 0 < δ) (i) : 0 < weight δ i := sub_pos.2 (by gcongr 1 / (?_ * δ) ^ 2; simp)

theorem weight_anti (z : 0 < δ) : Antitone (weight δ) := fun i j l => by
  have e (i : ℕ) : weight δ i = (1 / (i + 1) + 1 / (i + 2)) / ((i + 1) * (i + 2) * δ ^ 2) := by unfold weight; field
  rw [e, e]; gcongr

theorem Bounds.sum_le (b : Bounds h g ε) (e : 0 ≤ ε) (z : 0 < δ) (p : 0 < w) (n : ℕ) :
    ∑ i ∈ range n, weight δ i * (h (2 * δ / w / weight δ i) + ε * (2 * δ / w / weight δ i)) + 2 * δ / w ≤ 1 + ε + 2 / w * radius g δ ε n := by
  obtain ⟨D, r, σ, d0, r0, b⟩ := b
  choose pos pos' best cost slope using fun x : ℝ => b _ (sq_nonneg x)
  have main (n : ℕ) : ∑ i ∈ range n, weight δ i * (h (2 * δ / w / weight δ i) + ε * (2 * δ / w / weight δ i)) +
      D (((n + 1) * δ) ^ 2) / ((n + 1) * δ) ^ 2 + r (((n + 1) * δ) ^ 2) + 2 * δ / w ≤ 1 + ε + 2 / w * radius g δ ε n := by
    unfold radius
    induction n with
    | zero =>
      simp only [sum_range_zero, Nat.cast_zero, zero_add, one_mul]
      linear_combination (norm := (apply le_of_eq; field)) (best δ 0 le_rfl + d0) / δ ^ 2 + r0 + 2 * δ / w * e
    | succ n i =>
      have q := weight_pos z n
      have c := mul_le_mul_of_nonneg_left (cost ((n + 1) * δ) (2 * δ / w / weight δ n) (by positivity)) q.le
      rw [sum_range_succ, sum_range_succ, Nat.cast_succ, mul_add (weight δ n), mul_left_comm _ ε, mul_div_cancel₀ _ q.ne']
      rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ q.ne'] at c
      generalize ∑ i ∈ range n, weight δ i * (h (2 * δ / w / weight δ i) + ε * (2 * δ / w / weight δ i)) = T at i
      generalize h (2 * δ / w / weight δ n) = H at c
      generalize ∑ i ∈ range n, ((g (((i + 1) * δ) ^ 2) - g ((i * δ) ^ 2) + 2 * ε * ((i + 1) * δ) ^ 2) / ((2 * i + 1) * δ) + δ * ε) = R at i
      unfold weight at c ⊢
      linear_combination (norm := (apply le_of_eq; field)) i + c + best ((n + 1 + 1) * δ) _ (sq_nonneg ((n + 1) * δ)) / ((n + 1 + 1) * δ) ^ 2 +
        2 / w * slope ((n + 1) * δ) ((n * δ) ^ 2) ⟨sq_nonneg _, by gcongr; simp⟩ / ((2 * n + 1) * δ)
  grw [← main, ← pos, ← pos']
  simp

theorem le_sum (z : 0 < δ) (p : 0 < w) (s0 : 0 ≤ s) (n : ℕ) :
    3 * s ≤ ∑ i ∈ range n, weight δ i * min (s ^ 3 * w ^ 2) (2 * δ / w / weight δ i) + 2 * δ / w + s ^ 3 * w ^ 2 / ((n + 1) * δ) ^ 2 := by
  have mean (x) (_ : 0 < x) : 3 * s ≤ 2 * x / w + s ^ 3 * w ^ 2 / x ^ 2 := by
    linear_combination (norm := (apply le_of_eq; field)) (2 * x + s * w) / (w * x ^ 2) * sq_nonneg (x - s * w)
  induction n with
  | zero => simpa using mean δ z
  | succ n i =>
    obtain l | l := le_total (s ^ 3 * w ^ 2) (2 * δ / w / weight δ n)
    · rw [sum_range_succ, min_eq_left l, Nat.cast_succ, weight.eq_1 δ n]
      linear_combination i
    rw [sum_congr rfl (g := fun _ => 2 * δ / w) fun j m => by
      rw [min_eq_right (le_trans (div_le_div_of_nonneg_left (by positivity) (weight_pos z n) (weight_anti z (mem_range_succ_iff.1 m))) l),
        mul_div_cancel₀ _ (weight_pos z j).ne'], sum_const, card_range, nsmul_eq_mul]
    linear_combination mean (((n + 1 : ℕ) + 1) * δ) (by positivity)

theorem line_le (i : IsHull h) (α β : ℝ) (z : 0 ≤ u) (m : Λ ∈ Set.Icc u v) (a : α + β * u ≤ h u) (b : α + β * v ≤ h v) : α + β * Λ ≤ h Λ := by
  have l := m.1.trans m.2
  obtain ⟨p, q, p0, q0, e, rfl⟩ := Icc_subset_segment m
  have c := i.concaveOn.2 z (z.trans l) p0 q0 e
  simp only [smul_eq_mul] at c ⊢
  linear_combination c + p * a + q * b - α * e

theorem two_le (i : IsHull h) (e : 0 ≤ ε) (z : 0 ≤ u) (o : u ≤ v) (a : u ≤ h u + ε * u) (b : (1 - θ) * u + θ * v ≤ h v + ε * v) (l : 0 ≤ Λ) :
    (1 - θ) * min u Λ + θ * min v Λ ≤ h Λ + ε * Λ := by
  obtain p | p := le_total Λ u
  · rw [min_eq_right p, min_eq_right (p.trans o)]
    linarith [line_le i 0 (1 - ε) le_rfl ⟨l, p⟩ (by simp [i.zero]) (by linarith)]
  obtain q | q := le_total Λ v
  · rw [min_eq_left p, min_eq_right q]
    linarith [line_le i ((1 - θ) * u) (θ - ε) z ⟨p, q⟩ (by linarith) (by linarith)]
  rw [min_eq_left p, min_eq_left q]
  linear_combination b + i.mono (z.trans o) q + ε * q

theorem Bounds.le_radius (b : Bounds h g ε) (i : IsHull h) (e : 0 ≤ ε) (z : 0 < δ) (p : 0 < w) (o : 1 < s) (d0 : 0 ≤ d) (d1 : 2 * d ≤ (s ^ 3 - 1) * w)
    (full : w ^ 2 ≤ h (w ^ 2) + ε * w ^ 2) (many : w ^ 2 + 2 * w * d ≤ h (s ^ 3 * w ^ 2) + ε * (s ^ 3 * w ^ 2)) (n : ℕ) :
    w + d / s ^ 2 ≤ radius g δ ε n + w / 2 * (ε + s ^ 3 * w ^ 2 / ((n + 1) * δ) ^ 2) := by
  have s0 := one_pos.trans o
  have s1 : 1 < s ^ 3 := one_lt_pow₀ o three_ne_zero
  have s2 := sub_pos.2 s1
  obtain ⟨θ, t0, t1, rfl⟩ : ∃ θ, 0 ≤ θ ∧ 0 ≤ 1 - θ ∧ d = θ * (s ^ 3 - 1) * w / 2 :=
    ⟨2 * d / ((s ^ 3 - 1) * w), by positivity, sub_nonneg.2 (div_le_one_of_le₀ d1 (by positivity)), by field⟩
  have le : w ^ 2 ≤ s ^ 3 * w ^ 2 := le_mul_of_one_le_left (sq_nonneg _) s1.le
  have a := sum_le_sum fun j (_ : j ∈ range n) => mul_le_mul_of_nonneg_left (two_le (θ := θ) i e (sq_nonneg w) le full (by linarith)
    (div_nonneg (show 0 ≤ 2 * δ / w by positivity) (weight_pos z j).le)) (weight_pos z j).le
  conv_lhs at a => simp only [mul_add, mul_left_comm (weight δ _), sum_add_distrib, ← mul_sum]
  have a₁ := le_sum z p zero_le_one n
  simp only [one_pow, one_mul] at a₁
  have c : (s ^ 3 - 1) / s ^ 2 ≤ 3 * (s - 1) := by
    linear_combination (norm := (apply le_of_eq; field)) (2 * s + 1) / s ^ 2 * sq_nonneg (s - 1)
  have : 2 + θ * ((s ^ 3 - 1) / s ^ 2) ≤ ε + 2 / w * radius g δ ε n + s ^ 3 * w ^ 2 / ((n + 1) * δ) ^ 2 := by
    linear_combination a + b.sum_le e z p n + (1 - θ) * (a₁ + le / ((n + 1) * δ) ^ 2) + θ * (le_sum z p s0.le n + c)
  linear_combination (norm := (apply le_of_eq; field)) w / 2 * this

theorem radius_le (z : 0 < δ) (e : 0 ≤ ε) (n : ℕ) : radius g δ ε n ≤ radius g δ 0 n + ε * radius 0 δ 1 n := by
  simp only [radius, mul_add ε, mul_sum]
  rw [add_add_add_comm, ← sum_add_distrib]
  exact add_le_add (by nlinarith) (sum_le_sum fun i _ => le_of_eq (by simp only [Pi.zero_apply]; ring))

theorem exists_line (z : 0 < δ) (n : ℕ) : ∃ (s : Finset (Option ℕ)) (c Λ : Option ℕ → ℝ), (∀ a ∈ s, 0 ≤ c a) ∧ (∀ a ∈ s, 0 ≤ Λ a) ∧
    (∀ u ≥ 0, ∑ a ∈ s, c a * min u (Λ a) ≤ √u) ∧ ∀ f : ℝ → ℝ, f 0 = 0 → radius f δ 0 n = δ + ∑ a ∈ s, c a * f (Λ a) := by
  let w (i : ℕ) := ((2 * i + 1) * δ)⁻¹
  have abel (f : ℝ → ℝ) (z : f 0 = 0) : ∑ a ∈ insertNone (range n), a.elim (w n) (fun i => w i - w (i + 1)) * f ((a.elim n (· + 1) * δ) ^ 2) =
      ∑ i ∈ range n, (f (((i + 1) * δ) ^ 2) - f ((i * δ) ^ 2)) / ((2 * i + 1) * δ) := by
    simp only [sum_insertNone, Option.elim, w]
    induction n with
    | zero => simp [z]
    | succ n i => rw [sum_range_succ, sum_range_succ, ← i]; push_cast; ring
  refine ⟨insertNone (range n), (·.elim (w n) fun i => w i - w (i + 1)), fun a => (a.elim n (· + 1) * δ) ^ 2, ?_, fun _ _ => sq_nonneg _,
    fun u u0 => ?_, fun f z => by rw [abel f z]; simp [radius]⟩
  · rintro (_ | i) - <;> simp only [Option.elim, w, sub_nonneg]
    · positivity
    · gcongr; simp
  obtain ⟨s, s0, rfl⟩ : ∃ s ≥ 0, s ^ 2 = u := ⟨_, u.sqrt_nonneg, Real.sq_sqrt u0⟩
  rw [abel (min (s ^ 2)) (min_eq_right u0), Real.sqrt_sq s0]
  refine (sum_le_sum fun i _ => ?_).trans ((sum_range_sub (fun i : ℕ => min s (i * δ)) n).trans_le (by simp [s0.le]))
  have p : 0 ≤ i * δ := by positivity
  rw [div_le_iff₀ (by positivity), Nat.cast_succ, add_one_mul, add_one_mul, mul_assoc 2]
  generalize i * δ = x at p
  have sq {y : ℝ} (h : 0 ≤ y) : min (s ^ 2) (y ^ 2) = min s y ^ 2 := (pow_left_monotoneOn.map_min s0 h).symm
  rw [sq p, sq (by positivity)]
  obtain h | h := le_total s x
  · simp [h, le_add_of_le_of_nonneg h z.le]
  rw [min_eq_right h]
  nlinarith [min_le_right s (x + δ), le_min h (le_add_of_nonneg_right z.le)]

end SteinbergRankThree.Hodge.Ruzsa.Mean
