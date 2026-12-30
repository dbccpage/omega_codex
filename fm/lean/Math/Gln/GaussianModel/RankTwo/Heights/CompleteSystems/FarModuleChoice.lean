import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.FinitePrecisionModule

noncomputable section
namespace RankTwoForms.Heights.Complete
open GaussianFoundations GaussianFoundations.Galois Maass ValuedField Component Points Filter Topology MeasureTheory Set

variable {Ω E K : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] [Tensor K] [ValuedField K] {S : GenericSurface Ω}
  {j : SitedFieldEmbedding S.const.lin E} {𝒮 : Sizes S j} {emb : Posn → SitedFieldEmbedding E K} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f} {𝓢 : Surface K Q.P} {𝓕 : Frames 𝓢} {𝔭 : Pads S}
  [Counted 𝓢] {φ : Lattices.Lat → ℝ} {η ε : ℝ} (cheap : HasPresentations 𝒮 emb Q 𝓕) (t : Descent.IsType φ) (half : ∀ x, |φ x| ≤ 1 / 2) (hη : η ∈ Ioc 0 (1 / 8))
include cheap t half hη

set_option maxHeartbeats 600000 in
theorem eventually_stage (m : ℕ) (hε : ε ∈ Ioc 0 1) : ∃ θ ∈ Ioc 0 ε, ∃ C₁, ∀ᶠ r : ℝ in atTop, ∀ (ψ : Level) V, ∫ x, ψ x = 0 → (∀ x, |ψ x - φ x| ≤ 1 / r ^ 2) →
    (∀ n, 𝔭.At Q 𝓢 (r ^ 2) n (V n) ∧ 𝓕.Pad (V n).toSample₂) → ∃ C n μ Λ Ψ, 4 ≤ C ∧ n ∈ Icc (1 - η) 1 ∧ (∀ i, Λ i ∈ Icc (𝔭.price i) (2 * 𝔭.price i)) ∧ C ≤ C₁ ∧
      Stage 𝒮 emb 𝓕 𝔭 η (1 - 2 * η - ∫ x, φ x ^ 2) ε θ r m V (.far r C n ψ) μ Λ Ψ := by
  obtain ⟨η0, η1⟩ := hη; obtain ⟨ε0, ε1⟩ := hε
  obtain ⟨G, G1, hG⟩ := ((eventually_ge_atTop 1).and (Filter.eventually_all.2 fun i : Fin m => eventually_ge_atTop (1 / (𝔭.sys i).rank))).exists
  obtain ⟨ε', ε'0, cheap⟩ := cheap φ t 𝔭 m (ε / 100) (by positivity)
  obtain ⟨N, N1, N₁, N₂⟩ := (tendsto_natCast_atTop_atTop.eventually ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop (72 * G / ε')).and (eventually_ge_atTop (3500 * G / ε))))).exists
  have N0 : (0 : ℝ) < N := by linarith
  obtain ⟨ε'', ε''0, cheap⟩ := cheap (4 * N)⁻¹ ⟨by positivity, by rw [inv_eq_one_div]; gcongr; linarith⟩
  obtain ⟨δ, δ0, δ₁, δ₂, δ₃⟩ : ∃ δ > 0, δ ≤ ε'' / 2 ∧ δ ≤ 1 / N ^ 2 ∧ δ ≤ ε / 4 := ⟨min (ε'' / 2) (min (1 / N ^ 2) (ε / 4)), by positivity, by simp⟩
  obtain ⟨M, M2, hM⟩ := ((eventually_ge_atTop 2).and (tendsto_natCast_atTop_atTop.eventually_ge_atTop (14 / δ))).exists
  obtain ⟨θ, θ0, eq⟩ : ∃ θ > 0, η = 4 * M * (4 * θ) := ⟨η / (16 * M), by positivity, by field_simp; norm_num⟩
  have fine : 56 * (4 * θ) ≤ δ * η := by rw [eq]; nlinarith [(div_le_iff₀ δ0).1 hM]
  have θδ : θ ≤ δ := by nlinarith
  rw [← div_le_iff₀ η0] at fine
  obtain ⟨ℓ, hℓ, B, cheap⟩ := cheap θ ⟨θ0, by linarith⟩ (θ ^ 2) (by positivity)
  obtain ⟨C, big, cheap⟩ := ((eventually_ge_atTop (1 + 2 * max 2 B)).and (eventually_forall_ge_atTop.2 cheap)).exists
  have C4 : 4 ≤ C := by linarith [le_max_left 2 B]
  have le (i : ℕ) : C ≤ C * 8 ^ i := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
  refine ⟨θ, ⟨θ0, by linarith⟩, 8 * (C * 8 ^ (M + 1)), ?_⟩
  have inv {x : ℝ} (p : 0 < x) : ∀ᶠ r : ℝ in atTop, 1 / r ^ 2 < x := (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero)).eventually (gt_mem_nhds p)
  filter_upwards [eventually_ge_atTop 1, inv θ0, inv (by positivity : 0 < η ^ 2 / 2), 𝓕.exists_steady M2 (by positivity) eq η1 big,
    (tendsto_rpow_atTop (by linarith : 0 < ε - ε / 100)).eventually_ge_atTop (1 / ℓ),
    (finite_Iic (M + 1)).eventually_all.2 fun i _ => eventually_imp_distrib_left.2 (cheap _ (le i) (1 - η + i * (4 * θ)))] with r r1 r₁ r₂ steady r₃ cheap ψ V mean near pads
  have r0 : 0 < r := by linarith
  have r2 := pow_pos r0 2
  obtain ⟨var, quarter⟩ := integral_sq_le t half near (by linarith)
  obtain ⟨i, hi, μ, s⟩ := steady ψ ⟨fun x => le_max_of_le_left (by linarith [abs_sub_abs_le_abs_sub (ψ x) (φ x), near x, half x]), mean⟩ (by linarith)
  have ⟨n₁, n₂⟩ := s.mem; have μ₂ := s.range.2
  have μ₁ : 1 - 2 * η - ∫ x, φ x ^ 2 ≤ μ := by linarith [s.range.1]
  have μ0 : 1 / 2 ≤ μ := by linarith
  specialize cheap i hi ⟨by linarith, by linarith⟩ μ ⟨by linarith, μ₂⟩
  have C₁ : 8 * (C * 8 ^ i) ≤ 8 * (C * 8 ^ (M + 1)) := by gcongr; norm_num
  replace C4 := C4.trans (le i)
  clear steady eq hM big le r₂ var quarter inv
  generalize C * 8 ^ i = c at *; generalize 1 - η + i * (4 * θ) = n at *
  have τn := Kind.near_far r (8 * c) (n + 4 * θ) ψ
  have above {σ : Kind} {ζ} (z) (k) : 𝓕.vol σ ≤ (μ + (8 * ζ / η + ε)) * r ^ 2 := (s.above z k).trans <| by
    rw [add_div]; gcongr; exact le_trans (by gcongr; norm_num) (fine.trans (by linarith))
  have raise := above ⟨le_rfl, by positivity⟩ ((τn.raise r1 θ0.le).mono r1)
  rw [mul_zero, zero_div, zero_add] at raise
  have three := raise.trans (mul_le_mul_of_nonneg_right (by linarith : _ ≤ (3 : ℝ)) r2.le)
  choose Λ hΛ bend using fun i => exists_second_difference_le (𝓕.concaveOn_hull s.valid θ0 (pads i).1.1 (pads i).2) (𝓕.monotoneOn_hull s.valid θ0 (pads i).1.1 (pads i).2)
    (fun _ => 𝓕.hull_mem s.valid θ0 (pads i).1.1 (pads i).2) (mul_pos (𝔭.pos i) r2) (Nat.cast_pos.1 N0)
  obtain ⟨Λ, rfl⟩ : ∃ Λ' : ℕ → ℝ, Λ = (Λ' · * r ^ 2) := ⟨(Λ · / r ^ 2), by simp [r2.ne']⟩
  have price (i) : Λ i ∈ Icc (𝔭.price i) (2 * 𝔭.price i) := ⟨le_of_mul_le_mul_right (hΛ i).1.le r2, le_of_mul_le_mul_right ((hΛ i).2.trans (mul_assoc ..).ge) r2⟩
  have := 𝓢.g.nonempty
  have girth (i : Fin m) : girth (V i) ∈ Icc 0 G :=
    ⟨zero_le_one.trans (one_le_girth (pads i).1.1), by simpa [girth, (pads i).1.source, (pads i).1.rank] using hG i⟩
  have sets (σ : Kind) := eventually_imp_distrib_left.2 fun (⟨v, b, jump, top, low⟩ : σ.Valid ∧ 𝓕.Below σ (.far r (8 * c) (n + 4 * θ) ψ) ∧
      𝓕.dim (.far r (8 * c) (n + 4 * θ) ψ) θ - 𝓕.dim σ θ ≤ δ * r ^ 2 ∧ 𝓕.vol (σ.raise θ) ≤ μ * r ^ 2 ∧ (μ - δ) * r ^ 2 ≤ 𝓕.vol σ) =>
    have jumps {x} (h : x ∈ Icc 0 G) : x * (θ * (𝓕.dim (.far r (8 * c) (n + 4 * θ) ψ) θ - 𝓕.dim σ θ)) ≤ G * (θ * (1 / N ^ 2 * r ^ 2)) := by
      have := h.1; grw [jump, δ₂, h.2]
    (b.eventually_alike (V := fun i : Fin m => V i) (Λ := (·.elim (4 * r ^ 2) (Λ · * r ^ 2))) (s := (𝔭.price · * r ^ 2 / N)) (u := G * (θ * (1 / N ^ 2 * r ^ 2))) v θ0
      ⟨𝔭.countable, fun i => (pads i).1.1, fun i => (pads i).1.sites.le, fun i => (pads i).2⟩ (mul_pos four_pos r2)
      (by rintro _ (rfl | rfl) <;> dsimp only [Option.elim] <;> nlinarith only [top, three, r2, μ₂]) N1 (by positivity)
      (fun i => ⟨⟨div_pos (mul_pos (𝔭.pos i) r2) N0, (div_le_self (mul_pos (𝔭.pos i) r2).le N1).trans_lt (hΛ i).1⟩, (hΛ i).2.trans_eq (by field_simp)⟩)
      ((one_mul _).ge.trans (jumps ⟨zero_le_one, G1⟩)) (fun i => jumps (girth i)) fun i => (bend i).trans <| by
        have := (girth i).1; grw [𝓕.dim_le_vol s.valid θ0, three, (girth i).2]; apply le_of_eq; ring).and
      ((𝓕.tendsto_hull v θ0.le (mul_pos three_pos r2) (by nlinarith only [top, r2, μ₂])).eventually_const_le (u := (μ - ε'') * r ^ 2 * θ) <| by
        rw [mul_comm]; gcongr; exact lt_of_lt_of_le (by gcongr; linarith) (low.trans (𝓕.vol_le v θ0)))
  obtain ⟨Φ, ξ, O, costs, hξ, meas, most, legs⟩ := cheap (Λ ·) (V ·) _ (price ·) (fun i => (pads i).1) sets
  have cost : r ^ (2 + ε / 100) ≤ r ^ (2 + ε) * ℓ := by
    rw [show 2 + ε = 2 + ε / 100 + (ε - ε / 100) by ring, Real.rpow_add r0 _ (ε - _), mul_assoc]
    exact le_mul_of_one_le_right (by positivity) ((div_le_iff₀ hℓ.1).1 r₃)
  obtain ⟨Ψ, h⟩ := exists_presentation (𝓕 := 𝓕) (emb := emb) (𝔭 := 𝔭) (V := V) (Λ := (Λ · * r ^ 2)) (Λ₀ := 4 * r ^ 2) (v := μ * r ^ 2) (ε := ε / 2) s.valid θ0 (by positivity)
    ⟨by positivity, by linarith⟩ (fun n i => 𝒮.mono (costs n i) cost) ((Real.one_le_rpow r1 (by positivity)).trans cost) hξ hℓ meas
    (most.trans_le' (mul_le_mul_of_nonneg_right (by linarith) hℓ.1.le)) fun u good => by
      obtain ⟨C', hC, χ, bound, zero, close, y, late, off, lies, alike⟩ := legs u good
      obtain ⟨v, b, jump, top, low, dims⟩ := s.near r1 θ0 rfl η0 (by linarith) C4 fine ⟨fun x => le_max_of_le_right (bound x), zero⟩
        (by linarith [integral_sub_sq_le t near χ, pow_lt_pow_left₀ r₁ (by positivity) two_ne_zero]) hC
      obtain ⟨h, flat⟩ := late ⟨v, b, jump, top, low⟩; obtain ⟨gaps, same⟩ := h ⟨off, lies⟩
      have unit (x : ℝ) : x * N * (G * (θ * (1 / N ^ 2 * r ^ 2))) = x * G / N * θ * r ^ 2 := by field_simp
      simp only [one_mul, mul_assoc _ (Λ _)] at alike
      specialize alike (fun x h => (dims x (by simp at h; rcases h with rfl | rfl <;> simp [θ0.le])).trans (by gcongr; linarith)) flat
        fun i => (gaps i).trans (by rw [unit]; gcongr; exact (div_le_comm₀ ε'0 N0).1 N₁)
      refine same.mono fun y' h o => ((h o).symm.trans alike 𝔭.countable).mono ?_
      have : 24 * (35 * G / N) + ε / 100 ≤ ε / 2 * μ := by linear_combination 24 / 100 * (div_le_comm₀ ε0 N0).1 N₂ + ε / 2 * μ0
      rw [unit]; linear_combination θ * r ^ 2 * this
  exact ⟨8 * c, n + 4 * θ, μ, Λ, Ψ, by linarith, ⟨by linarith, by linarith⟩, price, C₁, ⟨s.valid, s.vol, μ₁, μ₂⟩, raise,
    fun z => above z (((τn.add r1 z.1).raise r1 θ0.le).mono r1 (d := by linarith [z.2])), fun l o => h l (by linarith)⟩

theorem exists_choice (pads : ∀ σ > 0, ∀ n, ∃ V, 𝔭.At Q 𝓢 σ n V ∧ 𝓕.Pad V.toSample₂) {g : ℝ → ℝ} {θ₀ : ℕ → ℝ} (slow : Tendsto g atTop atTop) (deep : Tendsto θ₀ atTop (𝓝 0)) :
    ∃ 𝒞 : Choice 𝔭 Q 𝓕 φ (1 - 2 * η - ∫ x, φ x ^ 2) θ₀ (IsPresentedWithBoundedSize 𝒮 emb 𝔭), 𝒞.Slow η g := by
  have ε (l : ℕ) : 1 / (l + 1 : ℝ) ∈ Ioc 0 1 := ⟨by positivity, div_le_one_of_le₀ (by simp) (by positivity)⟩
  have r : Tendsto (fun k : ℕ => (k + 1 : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  choose θ hθ C₁ stage using fun l => eventually_stage (𝔭 := 𝔭) cheap t half hη l (ε l)
  choose ψ mean near using fun k : ℕ => exists_level (h := 1 / (k + 1) ^ 2) t.measurable half t.mean (by positivity)
  choose V pads using fun k : ℕ => pads ((k + 1) ^ 2) (by positivity)
  obtain ⟨l, large, h⟩ := exists_slow fun l => (r.eventually (stage l)).and (((slow.comp r).eventually_ge_atTop (C₁ l)).and 
    ((deep.eventually_le_const (hθ l).1).and ((r.const_mul_atTop (ε l).1).eventually_ge_atTop (C₁ l))))
  replace h := h.mono fun k h => h _ le_rfl
  have small := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ).comp large
  obtain ⟨k₀, h₀⟩ := eventually_atTop.1 h
  have (k : ℕ) : ∃ C n μ Λ Ψ, 4 ≤ C ∧ n ∈ Icc (1 - η) 1 ∧ (∀ i, Λ i ∈ Icc (𝔭.price i) (2 * 𝔭.price i)) ∧ (k₀ ≤ k → C ≤ C₁ (l k) ∧
      Stage 𝒮 emb 𝓕 𝔭 η (1 - 2 * η - ∫ x, φ x ^ 2) (1 / (l k + 1)) (θ (l k)) (k + 1) (l k) (V k) (.far (k + 1) C n (ψ k)) μ Λ Ψ) := by
    by_cases o : k₀ ≤ k
    · simpa only [o, true_imp_iff] using (h₀ k o).1 _ _ (mean k) (near k) (pads k)
    · exact ⟨4, 1, 0, 𝔭.price, ⊥, le_rfl, by simp [hη.1.le], fun i => ⟨le_rfl, by linarith [𝔭.pos i]⟩, (absurd · o)⟩
  choose C n μ Λ Ψ hC hn price s using this
  replace s := (eventually_ge_atTop k₀).mono s
  have alike (m : ℕ) {e} (p : 0 < e) := (s.and ((large.eventually_ge_atTop m).and (small.eventually_le_const p))).mono fun k h => h.1.2.alike h.2.1 h.2.2
  refine ⟨⟨⟨(· + 1), C, n, ψ, by simp, r, fun k => Icc_subset_Icc_left (by linarith [hη.2]) (hn k), hC, near⟩, fun _ => rfl, (θ <| l ·), μ,
    fun k => (k + 1) ^ (2 + 1 / (l k + 1 : ℝ)), fun k => ⟨(hθ _).1, (hθ _).2.trans (ε _).2⟩, squeeze_zero (fun _ => (hθ _).1.le) (fun _ => (hθ _).2) small,
    h.mono fun _ h => h.2.2.1, s.mono fun _ h => h.2.vol, fun e p => ?_, fun e p => ?_, fun e p => ?_, V, fun k n => (pads k n).1, Λ, price, Ψ,
    fun m e p => (alike m p).mono fun _ h => h.2.mono fun _ h a b => h ⟨a, b⟩, fun m e p => (alike m p).mono fun _ => And.left,
    fun e p => (small.eventually_le_const p).mono fun k h => Real.rpow_le_rpow_of_exponent_le (by simp) (add_le_add le_rfl h)⟩,
    fun k => (hn k).1, (s.and h).mono fun _ h => h.1.1.trans h.2.2.1⟩
  · filter_upwards [s, h, small.eventually_le_const p] with k s h o
    refine ⟨?_, ?_⟩
    · exact (mul_le_mul_of_nonneg_right (s.1.trans (h.2.2.2.trans (mul_le_mul_of_nonneg_right o (by positivity)))) (by positivity)).trans_eq (by ring)
    simp [integral_sub (integrable_const _) ((ψ k).integrable.const_mul _), integral_const_mul, mean, -tsub_le_iff_right]
    constructor <;> linarith [(hn k).1, (hn k).2, hη.2]
  · filter_upwards [s, small.eventually_le_const p] with k h o using h.2.raise.trans (by gcongr; exact o)
  have η0 := hη.1
  filter_upwards [Icc_mem_nhdsGT (by positivity : 0 < η / 4), Icc_mem_nhdsGT (by positivity : 0 < e * η / 16)] with ζ z z'
  filter_upwards [s, small.eventually_le_const (half_pos p)] with k h o
  exact (h.2.add z).trans (by gcongr; exact (add_le_add ((div_le_iff₀ η0).2 (by linarith [z'.2])) o).trans (add_halves e).le)

end RankTwoForms.Heights.Complete
