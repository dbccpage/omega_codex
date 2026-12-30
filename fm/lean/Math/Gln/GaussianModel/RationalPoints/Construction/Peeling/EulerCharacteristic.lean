import Gln.GaussianModel.RationalPoints.Construction.Peeling.LongGrid

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Filter Topology Finset
variable {s e e' δ f : ℕ → ℝ} {B : ℝ}

structure Series (s : ℕ → ℝ) (h n : ℝ → ℝ) (B : ℝ) : Prop where
  mono : Monotone s
  le : ∀ᶠ N in atTop, ∑ i ∈ range N, (h (s i) + (s (i + 1) - s i) * n (i + 1)) ≤ B

theorem Series.const {h n : ℝ → ℝ} (l : h B ≤ 0) : Series (fun _ => B) h n 0 := ⟨monotone_const, .of_forall fun _ => sum_nonpos (by simp [l])⟩

theorem Tail.of_le (t : Tail s e) (n : ∀ i, 0 ≤ e' i) (l : ∀ i, e' i ≤ e i) : Tail s e' :=
  have p (i : ℕ) := sub_nonneg.2 (t.mono (i.le_add_right 1))
  ⟨t.mono, t.sum.of_nonneg_of_le (fun i => mul_nonneg (p i) (n _)) fun i => mul_le_mul_of_nonneg_left (l _) (p i),
    squeeze_zero_norm (fun i => by simp only [norm_mul, Real.norm_eq_abs]; gcongr 1; exact abs_le_abs_of_nonneg (n i) (l i)) (tendsto_zero_iff_norm_tendsto_zero.1 t.small)⟩

theorem Tail.add (t : Tail s e) (t' : Tail s e') : Tail s fun i => e i + e' i :=
  ⟨t.mono, by simpa only [mul_add] using t.sum.add t'.sum, by simpa [mul_add] using t.small.add t'.small⟩

theorem antitone_of_steps (h : ∀ i, f (i + 1) - f i + s i * (e (i + 1) - e i) ≤ δ i) :
    Antitone fun N => f N + s N * e N - ∑ i ∈ range N, (δ i + (s (i + 1) - s i) * e (i + 1)) :=
  antitone_nat_of_succ_le fun i => by rw [sum_range_succ]; linarith [h i]

theorem Tail.exists_tendsto (t : Tail s e) (m : Summable δ) (h : ∀ i, f (i + 1) - f i + s i * (e (i + 1) - e i) ≤ δ i) (low : ∀ᶠ i in atTop, B ≤ f i) :
    ∃ χ, Tendsto f atTop (𝓝 χ) := by
  have T := t.small.sub (m.add t.sum).tendsto_sum_tsum_nat
  obtain k | ⟨_, k⟩ := tendsto_atTop_of_antitone (antitone_of_steps h)
  · obtain ⟨i, a, b⟩ := (low.and ((k.atBot_add T.neg).eventually_lt_atBot B)).exists; linarith
  · exact ⟨_, (k.sub T).congr fun _ => by ring⟩

theorem tendsto_increment {q : ℝ → ℝ} {d χ : ℝ} (t : Tendsto (fun a => q a - a * d) atTop (𝓝 χ)) (μ : ℝ) : Tendsto (fun a => q a - q (a - μ)) atTop (𝓝 (μ * d)) := by
  convert (t.sub (t.comp (tendsto_atTop_add_const_right _ (-μ) tendsto_id))).add_const (μ * d) using 2 <;> simp [← sub_eq_add_neg]; ring

theorem tendsto_of_sum {σ τ : Type*} [Fintype σ] {l : Filter τ} {p d : σ → ℝ} {g : σ → τ → ℝ} (pos : ∀ i, 0 < p i)
    (t : Tendsto (fun a => ∑ i, p i * g i a) l (𝓝 (∑ i, p i * d i))) (up : ∀ i, ∀ ε > 0, ∀ᶠ a in l, g i a ≤ d i + ε) (i) : Tendsto (g i) l (𝓝 (d i)) := by
  refine tendsto_order.2 ⟨fun r h => ?_, fun r h => (up i _ (half_pos (sub_pos.2 h))).mono fun _ _ => by linarith⟩
  obtain ⟨ε, q, e⟩ := exists_pos (eventually_mul_le (∑ i, p i + 1) (mul_pos (pos i) (sub_pos.2 h)))
  filter_upwards [eventually_all.2 (up · ε q), t.eventually_const_lt (sub_lt_self _ q)] with a u b
  have := single_le_sum (fun j _ => mul_nonneg (pos j).le (sub_nonneg.2 (u j))) (mem_univ i)
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← sum_mul] at this
  exact lt_of_mul_lt_mul_left (by linarith [mul_pos (pos i) q]) (pos i).le

variable {α : Type*} [Lattice α] [OrderBot α] [RankLattice α] {D : Deg α} {Y : α}

theorem Deg.ApproxSlopeBoundPrice.h0_bot_le {δ K} (p : D.ApproxSlopeBoundPrice Y δ K) : D.h0 ⊥ Y K ≤ D.d Y + K * rk Y + δ := by
  have := p.h1_le D.bot bot_le; simp only [Deg.h1_eq, D.d_bot, rk_bot] at this; linarith

theorem Deg.eventually_le {τ : Type*} {l : Filter τ} {g n μ : τ → ℝ} (y : D.C Y) (m : ∀ᶠ a in l, μ a ∈ Set.Icc 0 B)
    (t : Tendsto (fun a => n a - μ a * rk Y) l (𝓝 0)) (h : ∀ s, ∀ᶠ a in l, g a + s * n a ≤ μ a * D.h0 ⊥ Y s) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ a in l, g a ≤ μ a * D.d Y + ε := by
  obtain ⟨δ, q, e⟩ := exists_pos (eventually_mul_le B (half_pos p))
  obtain ⟨K, k⟩ := D.exists_approxSlopeBoundPrice y q
  filter_upwards [m, h K, (t.const_mul K).eventually_const_le (sub_lt_self _ (half_pos p))] with a m h t
  linarith [mul_le_mul_of_nonneg_left k.h0_bot_le m.1, mul_le_mul_of_nonneg_right m.2 q.le]

theorem Along.exists_chi (X : Along α) {q : ℕ → ℝ} (y : D.Moderate s Y) (t : Tail s fun a => X.h0 ⊥ Y a - a * rk Y - X.d Y)
    (h : ∀ (a : ℕ) s, q (a + 1) - q a + s * (X.h0 ⊥ Y (a + 1) - X.h0 ⊥ Y a) ≤ D.h0 ⊥ Y s) (low : ∀ᶠ a : ℕ in atTop, B ≤ q a - a * D.d Y) :
    ∃ χ, Tendsto (fun a : ℕ => q a - a * D.d Y) atTop (𝓝 χ) :=
  let ⟨_, m, p⟩ := y; t.exists_tendsto m (fun a => by push_cast; linarith [h a (s a), (p a).h0_bot_le]) low

end GaussianFoundations.Points.Construction.Peel
