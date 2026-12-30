import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Roofs.ChebyshevBound

namespace Maass.Varieties.Printed.Roofs
open GaussianFoundations GaussianFoundations.Galois Finset Filter Topology Real Maass.Roofs
noncomputable section

theorem tendsto_floor_mul {t : ℝ} (h : 0 ≤ t) : Tendsto (fun a : ℕ => (⌊t * a⌋₊ / a : ℝ)) atTop (𝓝 t) :=
  (tendsto_nat_floor_mul_div_atTop h).comp tendsto_natCast_atTop_atTop

theorem large_numbers {p θ : ℕ → ℝ} {c ε : ℝ} (p0 : ∀ i, 0 ≤ p i) (pos : 0 < p 0) (tail : ∀ i, 1 - ∑ l ∈ range (i + 1), p l ∈ Set.Icc 0 (θ i))
    (sum : HasSum θ c) (e : 0 < ε) : ∀ᶠ a : ℕ in atTop, ∃ L n m : ℕ, ∑ i ∈ range (L + 1), p i * i ≤ c ∧ a * c < n ∧ m < a * p 0 ∧
      dist (n / a : ℝ) c ≤ ε ∧ dist (m / a : ℝ) (p 0) ≤ ε ∧
        1 - ε < 1 - a * (1 - ∑ l ∈ range (L + 1), p l) - a * L * c / (n - a * c) ^ 2 - a / (a * p 0 - m) ^ 2 := by
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℝ, ∀ i, 1 - ∑ l ∈ range (i + 1), p l = f i := ⟨_, fun _ => rfl⟩
  simp only [hf] at tail ⊢
  have t0 (i) := (tail i).1.trans (tail i).2
  have c0 := sum.nonneg t0
  have step (i) : f (i + 1) = f i - p (i + 1) := by rw [← hf, ← hf, sum_range_succ]; ring
  have mean (L) : ∑ i ∈ range (L + 1), p i * i + L * f L = ∑ i ∈ range L, f i := by
    induction L with
    | zero => simp
    | succ L h => rw [sum_range_succ, sum_range_succ f, ← h, step]; push_cast; ring
  have small : Tendsto (fun l : ℕ => l * f (l + l)) atTop (𝓝 0) := by
    refine squeeze_zero (fun l => mul_nonneg l.cast_nonneg (tail _).1) (fun l => ?_)
      (sub_self c ▸ (sum.tendsto_sum_nat.comp (tendsto_id.atTop_add_atTop tendsto_id)).sub sum.tendsto_sum_nat)
    simpa [sum_range_add] using card_nsmul_le_sum (range l) (fun i => θ (l + i)) (f (l + l)) fun i h =>
      (antitone_nat_of_succ_le (f := f) (fun i => by simp [step, p0]) (by simpa using mem_range_le h)).trans (tail (l + i)).2
  obtain ⟨u, lo, hi⟩ := exists_between (max_lt pos (sub_lt_self (p 0) e))
  obtain ⟨v, lo', hi'⟩ := exists_between (lt_add_of_pos_right c e)
  obtain ⟨γ, g0, g⟩ := Degree.exists_small (fun γ => (γ + γ) * c / (v - c) ^ 2) (b := ε) (by simpa)
  rw [max_lt_iff] at lo
  have tl := tendsto_floor_mul g0.le
  have tm := tendsto_floor_mul lo.1.le
  have tn := tendsto_floor_mul (c0.trans lo'.le)
  have lim := ((((small.comp (tendsto_nat_floor_mul_atTop γ g0)).div tl g0.ne').add
    (((tl.add tl).mul_const c).div ((tn.sub_const c).pow 2) (pow_pos (sub_pos.2 lo') 2).ne')).add
      ((tendsto_const_div_atTop_nhds_zero_nat 1).div ((tm.const_sub (p 0)).pow 2) (pow_pos (sub_pos.2 hi) 2).ne')).eventually_lt_const (u := ε) (by simpa using g)
  filter_upwards [lim, tm.eventually (Ioo_mem_nhds lo.2 hi), tn.eventually (Ioo_mem_nhds lo' hi'), eventually_gt_atTop 0,
    (tendsto_nat_floor_mul_atTop γ g0).eventually_gt_atTop 0] with a lim m n a0 l0
  refine ⟨⌊γ * a⌋₊ + ⌊γ * a⌋₊, _, _, (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (tail _).1)).trans
    ((mean _).trans_le ((sum_le_sum fun i _ => (tail i).2).trans (sum_le_hasSum _ (fun i _ => t0 i) sum))), (lt_div_iff₀' (by positivity)).1 n.1,
    (div_lt_iff₀' (by positivity)).1 m.2, abs_le.2 ⟨by linarith, by linarith⟩, abs_le.2 ⟨by linarith, by linarith⟩, ?_⟩
  rw [sub_sub, sub_sub, sub_lt_sub_iff_left]
  refine lt_of_eq_of_lt ?_ lim
  simp only [Pi.div_apply, Function.comp, Nat.cast_add, ← add_assoc]
  generalize ⌊γ * a⌋₊ = l, ⌊u * a⌋₊ = m, ⌊v * a⌋₊ = n at l0 ⊢
  refine congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_ <;> field_simp

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {ι : Type} [Fintype ι] {𝓕 : Varieties Ω ι}
  {X V W G : ∀ n, Sys (Ω n)} {C : ℕ → ∀ n, Sys (Ω n)} {j : I → ℕ} {τ c : ℝ} {θ : ℕ → ℝ}

theorem exists_law (t : 𝓕.Timed V j τ) (o : 𝓕.Over W) (cuts : ∀ i, 𝓕.IsCut V j ((1 - θ i) * exp (-τ)) (C i) (X * W ^ i)) :
    ∃ p : ℕ → ℝ, (∀ i, 0 ≤ p i) ∧ p 0 = 1 - θ 0 ∧ (∀ i, 1 - ∑ l ∈ range (i + 1), p l ∈ Set.Icc 0 (θ i)) ∧ ∀ L, ∀ δ > 0, ∀ q < exp (-τ), ∀ᶠ n in 𝓕.𝒰,
      ∃ (η : _) (s : IteratedProductSystems (𝓕.const n) (𝓕.field n) (V n) (X n) (W n) (j n) η), s.part 0 = C 0 n ∧ ∀ i ≤ L, η i ≤ δ ∧ q * p i ≤ s.share i := by
  have x : 𝓕.Over X := by simpa using (cuts 0).over
  choose e e0 lim cut using fun i => exists_slow_pos (cuts i).cut
  replace lim (i) : Tendsto (fun n => ∑ l ∈ range (i + 1), e l n) 𝓕.𝒰 (𝓝 0) := by simpa using tendsto_finsetSum (range (i + 1)) fun l _ => lim l
  have : ∀ᶠ n in 𝓕.𝒰, ∃ (u : ℕ → ℝ), (∃ s : IteratedProductSystems (𝓕.const n) (𝓕.field n) (V n) (X n) (W n) (j n) fun i => ∑ l ∈ range (i + 1), e l n,
      s.part 0 = C 0 n ∧ s.share = u) ∧ ∀ i, u i ∈ Set.Icc 0 1 ∧ ∑ l ∈ range (i + 1), u l ≤ (1 - (V n).rank) ^ j n + ∑ l ∈ range (i + 1), e l n ∧
        (Sys.IsCut (𝓕.const n) (V n) (j n) (e i n) (C i n) (X n * W n ^ i) → (C i n).rank / (X n * W n ^ i).rank ≤ ∑ l ∈ range (i + 1), u l) := by
    filter_upwards [x, o, t.over, cut 0] with n x o v first
    have this (i) : ∃ D, Sys.IsCut (𝓕.const n) (V n) (j n) (e i n) D (X n * W n ^ i) ∧ (Sys.IsCut (𝓕.const n) (V n) (j n) (e i n) (C i n) (X n * W n ^ i) → D = C i n) :=
      Classical.byCases (fun h => ⟨C i n, h, fun _ => rfl⟩) fun h =>
        (has_zero (𝓕.term n).rich v.source ⊤ (j n) 1 _).imp fun _ c => ⟨c.1.mono (e0 i n).le, (absurd · h)⟩
    choose D d same using this
    obtain ⟨s, z, h⟩ := exists_chain_sum_share_eq_rank_div (𝓕.term n).rich (𝓕.term n).swaps (𝓕.term n).le v.source x o d
    refine ⟨_, ⟨s, z.trans (same 0 first), rfl⟩, fun i => ?_⟩
    obtain ⟨Y, c, l, e⟩ := h i
    have p := (x.mul (o.pow i)).pos
    rw [e]
    exact ⟨⟨div_nonneg (Sys.rank_nonneg _) p.le, (div_le_one p).2 (s.whole i ▸ (Sys.isSub_sys (s.cut i).const (s.cut i).le _).rank_le)⟩,
      (div_le_iff₀ p).2 c.share_le, fun h => div_le_div_of_nonneg_right (same i h ▸ l) p.le⟩
  obtain ⟨u, h⟩ := this.choice
  have mem (i) := h.mono fun _ h => (h.2 i).1
  have tu (i) := 𝓕.tendsto_lim (mem i)
  have ts (i) := tendsto_finsetSum (range (i + 1)) fun l _ => tu l
  refine ⟨fun i => 𝓕.lim (u · i) / exp (-τ), fun i => div_nonneg (𝓕.lim_mem (mem i)).1 (exp_nonneg _), ?_, fun i => ?_, fun L δ d q lt => ?_⟩
  · exact (div_eq_iff (exp_ne_zero _)).2 (tendsto_nhds_unique (tu 0) ((cuts 0).share.congr' (h.mono fun n ⟨⟨s, a, b⟩, _⟩ => by simp [← b, IteratedProductSystems.share, a])))
  · rw [← sum_div, Set.mem_Icc, sub_nonneg, div_le_one (exp_pos _), sub_le_comm, le_div_iff₀ (exp_pos _)]
    exact ⟨by simpa using le_of_tendsto_of_tendsto (ts i) (t.tendsto_pow.add (lim i)) (h.mono fun _ h => (h.2 i).2.1),
      le_of_tendsto_of_tendsto (cuts i).share (ts i) ((cut i).mp (h.mono fun _ h => (h.2 i).2.2))⟩
  have big (i) : ∀ᶠ n in 𝓕.𝒰, q * (𝓕.lim (u · i) / exp (-τ)) ≤ u n i := by
    obtain z | p := (𝓕.lim_mem (mem i)).1.eq_or_lt
    · simpa [← z] using (mem i).mono fun _ => And.left
    · exact (tu i).eventually_const_le (by rw [mul_div_left_comm]; exact mul_lt_of_lt_one_right p ((div_lt_one (exp_pos _)).2 lt))
  filter_upwards [h, (Set.finite_Iic L).eventually_all.2 fun i _ => ((lim i).eventually_le_const d).and (big i)] with n ⟨⟨s, a, b⟩, _⟩ h
  exact ⟨_, s, a, b ▸ h⟩

variable (𝓕) in
def Long (V : ∀ n, Sys (Ω n)) (j : I → ℕ) (τ : ℝ) (S A : ℕ → ∀ n, Sys (Ω n)) : Prop :=
  ∀ δ > 0, ∀ᶠ a : ℕ in atTop, ∃ s, 𝓕.IsCut V (fun n => a * j n) s (S a) (A a) ∧ 1 - δ ≤ s * exp (a * τ)

theorem tendsto_of_dist_le {f : ℕ → ℝ} (h : ∀ ε > 0, ∀ᶠ a in atTop, dist (f a) c ≤ ε) : Tendsto f atTop (𝓝 c) :=
  Metric.nhds_basis_closedBall.tendsto_right_iff.2 h

theorem exists_long (t : 𝓕.Timed V j τ) (o : 𝓕.Over W) (cuts : ∀ i, 𝓕.IsCut V j ((1 - θ i) * exp (-τ)) (C i) (X * W ^ i)) (sum : HasSum θ c) (lt : θ 0 < 1) :
    ∃ (N M : ℕ → ℕ) (S : _), Tendsto (fun a => (N a / a : ℝ)) atTop (𝓝 c) ∧ Tendsto (fun a => (M a / a : ℝ)) atTop (𝓝 (1 - θ 0)) ∧
      Long 𝓕 V j τ S (fun a => X ^ a * W ^ N a) ∧ ∀ᶠ a in atTop, ∀ᶠ n in 𝓕.𝒰, IsSum (𝓕.const n) (𝓕.field n) (C 0 n ^ M a) (S a n) := by
  obtain ⟨p, p0, first, tail, supply⟩ := exists_law t o cuts
  have x : 𝓕.Over X := by simpa using (cuts 0).over
  obtain ⟨f, h⟩ := exists_diagonal_pos (l := atTop) (A := fun _ : ℕ => ℕ × ℕ × ∀ n, Sys (Ω n)) (p := fun ε a f =>
      dist (f.1 / a : ℝ) c ≤ ε ∧ dist (f.2.1 / a : ℝ) (p 0) ≤ ε ∧ (∃ s, 𝓕.IsCut V (fun n => a * j n) s f.2.2 (X ^ a * W ^ f.1) ∧ 1 - ε ≤ s * exp (a * τ)) ∧
        ∀ᶠ n in 𝓕.𝒰, IsSum (𝓕.const n) (𝓕.field n) (C 0 n ^ f.2.1) (f.2.2 n))
    (fun ε e => by
      filter_upwards [large_numbers p0 (by linarith) tail sum e] with a ⟨L, N, M, mean, hn, hm, dn, dm, big⟩
      generalize hw : (_ - _ - _ - _ : ℝ) = w at big
      obtain ⟨q, lt, q0, le⟩ := ((eventually_ge_nhds (exp_pos (-τ))).and ((((continuous_pow a).mul_const w).tendsto (exp (-τ))).eventually_const_le
        (mul_lt_mul_of_pos_left big (by positivity)))).exists_lt
      obtain ⟨η, -, lim, h⟩ := exists_slow_pos (l := (𝓕.𝒰 : Filter I))
        (p := fun δ n => Has (𝓕.const n) (𝓕.field n) (V n) (a * j n) δ (exp (-τ) ^ a * (1 - ε)) (C 0 n ^ M) (X n ^ a * W n ^ N)) fun δ d => by
          filter_upwards [supply L (δ / (2 * (L + 1)) ^ a) (by positivity) q lt, x, o, t.over] with n ⟨η, s, z, h⟩ x o v
          rw [← z]
          exact (s.has_pow (𝓕.term n).rich v.source x o (by positivity) q0 p0 (tail L).1 (by simp) mean h hn hm).mono
            (mul_div_cancel₀ _ (by positivity)).le (by rwa [hw])
      replace x := (x.pow a).mul (o.pow N)
      obtain ⟨s, S, cut, h⟩ := x.exists_isCut (j := fun n => a * j n) h lim
      refine ⟨(N, M, S), dn, dm, ⟨s, cut, ?_⟩, h.mono fun _ => And.left⟩
      have := ge_of_tendsto cut.share ((h.and x).mono fun _ h => (le_div_iff₀ h.2.pos).2 h.1.2)
      rwa [← exp_nat_mul, mul_neg, exp_neg, inv_mul_le_iff₀' (exp_pos _)] at this)
    fun _ l ⟨a, b, ⟨s, c, e⟩, h⟩ => ⟨a.trans l, b.trans l, ⟨s, c, by linarith⟩, h⟩
  exact ⟨fun a => (f a).1, fun a => (f a).2.1, fun a => (f a).2.2, tendsto_of_dist_le fun ε e => (h ε e).mono fun _ h => h.1,
    first ▸ tendsto_of_dist_le fun ε e => (h ε e).mono fun _ h => h.2.1, fun ε e => (h ε e).mono fun _ h => h.2.2.1, (h 1 one_pos).mono fun _ h => h.2.2.2⟩

end
end Maass.Varieties.Printed.Roofs
