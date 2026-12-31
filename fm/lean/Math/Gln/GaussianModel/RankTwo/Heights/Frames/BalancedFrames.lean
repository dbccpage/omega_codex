import Gln.GaussianModel.RankTwo.Heights.Frames.BalancedSystems

namespace RankTwoForms.Heights.Legs
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Points Set Real

theorem exists_errors {η ξ : ℝ} (p : 0 < η) (o : η ≤ 1 / 2) (q : 0 < ξ) (x : 2 * (720 * 13 ^ 8) ^ 2 * ξ ≤ η ^ 16) :
    ∃ (τ e : ℝ) (N : ℕ), η = 13 * τ ∧ 0 < τ ∧ 0 < e ∧ 720 * e = τ ^ 8 ∧ e ≤ 1 ∧ 1 ≤ e * N ∧ ξ * N ≤ e ∧ (1 : ℝ) ≤ N ∧ ξ ≤ e := by
  obtain ⟨τ, rfl⟩ : ∃ τ, η = 13 * τ := ⟨η / 13, by ring⟩
  have t : 0 < τ := by linarith
  obtain ⟨e, e0, he⟩ : ∃ e > 0, 720 * e = τ ^ 8 := ⟨τ ^ 8 / 720, by positivity, by ring⟩
  have e1 : e ≤ 1 := by linarith [pow_le_one₀ (n := 8) t.le (by linarith)]
  have x : ξ ≤ e ^ 2 / 2 := by linarith [congrArg (· ^ 2) he]
  have lo := (inv_le_iff_one_le_mul₀' e0).1 (Nat.le_ceil e⁻¹)
  have hi := calc ξ * ⌈e⁻¹⌉₊ ≤ e ^ 2 / 2 * (2 * e⁻¹) := by gcongr; exact Nat.ceil_le_two_mul (by gcongr; linarith)
    _ = e := by field_simp
  have N1 := lo.trans (mul_le_of_le_one_left (by positivity) e1)
  exact ⟨τ, e, _, rfl, t, e0, he, e1, lo, hi, N1, (le_mul_of_one_le_right q.le N1).trans hi⟩

variable {Ω E : Lin} [Tensor Ω] [Complete Ω] [Tensor E] [Complete E] [IsRich E] {S : GenericSurface Ω} {j : SitedFieldEmbedding S.const.lin E}
  {𝓛 : Legs S j} {y z δ A θ e τ μ σ σ' : ℝ} {X F F' : Sys (Fun E)} (B : 𝓛.HasBlocks)
include B

section
variable (w : 𝓛.Wide δ A θ e (σ ^ 2) (e * σ) F) (w' : 𝓛.Wide δ A θ e (σ' ^ 2) (e * σ) F') (h : 𝓛.Wide δ A θ e μ (e * σ) X)
  (f : Degrees S j (fun _ => (1 + e) * σ) F) (f' : Degrees S j (fun _ => (1 + e) * σ') F') (x : X.Over (surface S j).const (surface S j).field)
  (small : max z δ ≤ min e (e * σ)) (large : σ ≤ e * σ') (e' : 720 * e ≤ τ ^ 8) (o : τ ≤ 1)
include w w' h f f' x small large e' o

theorem HasBlocks.of_base (t : 0 < τ := by positivity) (p : 0 < θ := by positivity) (q : 0 < σ := by positivity) (l : 0 ≤ μ := by positivity)
    (d : 0 < δ := by positivity) (a : 0 < A := by positivity) (e0 : 0 < e := by positivity) : ∀ᶠ O in bases S j z, 𝓛.Likely τ fun u => ∀ M Y Y' N,
      𝓛.IsLattice u O.1 M → 𝓛.Reduces u F Y → 𝓛.Reduces u F' Y' → 𝓛.Reduces u X N → (M * Y).BalancedAt 𝓛.Q.w θ e (σ ^ 2 * O.2) →
      (M * Y').BalancedAt 𝓛.Q.w θ e (σ' ^ 2 * O.2) → (M * Y * N).BalancedAt 𝓛.Q.w θ (13 * τ) (μ * O.2) := by
  obtain ⟨V, v, late⟩ := B A a δ d
  obtain ⟨⟨D₁, d₁, w₁⟩, ⟨D₂, d₂, w₂⟩, D₃, d₃, w₃⟩ := And.intro (w V v) (And.intro (w' V v) (h V v))
  have le := e'.trans (pow_le_of_le_one t.le o (by simp))
  filter_upwards [Heights.eventually_isUpperBaseAt {F * F'}] with O k
  obtain ⟨T, bal, k'⟩ := (late.and_eventually (Heights.eventually_isUpperBaseAt {D₁ * D₂ * D₃ * (O.1 * F)})).exists
  refine ((w₁.and (w₂.and w₃)).mem.of_le (by linarith)).mono fun u ⟨i, w₁, w₂, w₃⟩ M Y Y' N m y y' n b b' => ?_
  obtain ⟨C, c, bal⟩ := bal u i
  have r {X} := 𝓛.exists_reduces (X := X) u
  obtain ⟨E₁, e₁⟩ := r d₁.over; obtain ⟨E₂, e₂⟩ := r d₂.over; obtain ⟨E₃, e₃⟩ := r d₃.over
  have := k.pos; have := k'.pos
  have w₁ := (e₂.mul e₃).isLattice.balancedAt (w₁ _ (e₁.mul y) _ _ _ this c bal)
  have w₂ := (e₁.mul e₃).isLattice.balancedAt (w₂ _ (e₂.mul y') _ _ _ this c bal)
  have w₃ := (e₁.mul e₂).isLattice.balancedAt (w₃ _ (e₃.mul n) _ _ _ this c bal)
  have c := c.mul ((e₁.mul e₂).mul e₃).isLattice
  have D := (d₁.mul d₂).mul d₃
  have P := k.precedes (ξ := (τ ^ 2) ^ 2) k' (by simp) (by simp) f f' (D.mono fun _ => by linarith) Huge.w_mem m c y.isLattice y'.isLattice b b'
    (by convert w₁ using 1; ac_rfl) (by convert w₂ using 1; ac_rfl) small large (by linarith) (by bound)
  have P := P.balancedAt (η := e) (Λ := μ * O.2) Huge.w_mem (m.mul y.isLattice) c n.isLattice (by simp [x, k.over.mul f.over, k'.over.mul D.over])
    (by convert w₃ using 1; exacts [by ac_rfl, by field_simp]) o
  exact P.mono le_rfl (by linarith)

theorem HasBlocks.balances (b : 𝓛.Balances y z θ e (σ ^ 2) F) (b' : 𝓛.Balances y z θ e (σ' ^ 2) F') (t : 0 < τ := by positivity) (p : 0 < θ := by positivity)
    (q : 0 < σ := by positivity) (l : 0 ≤ μ := by positivity) (d : 0 < δ := by positivity) (a : 0 < A := by positivity) (e0 : 0 < e := by positivity) :
    𝓛.Balances y z θ (13 * τ) μ (F * X) := by
  have le := e'.trans (pow_le_of_le_one t.le o (by simp))
  filter_upwards [b, b', 𝓛.sizeFilter_le_bases (B.of_base w w' h f f' x small large e' o), 𝓛.eventually_isUpperBaseAt_legs ∅] with O b b' h k
  refine ((b.and (b'.and h)).of_le (by linarith)).mono fun u ⟨b, b', h⟩ Z z => ?_
  have r {X} := 𝓛.exists_reduces (X := X) u
  obtain ⟨M, m⟩ := r k.over; obtain ⟨Y, y⟩ := r f.over; obtain ⟨Y', y'⟩ := r f'.over; obtain ⟨N, n⟩ := r x
  have := k.pos
  exact (((m.mul y).mul n).close (by rwa [mul_assoc])).balancedAt (h _ _ _ _ m.isLattice y y' n (b _ (m.mul y)) (b' _ (m.mul y')))

end

variable (flat : PlainFlat S j) (W : 𝓛.HasWidths)
include flat W

theorem HasBlocks.balances_wide : Moderate fun η ζ => ∀ θ > 0, ∀ r ≥ ζ⁻¹, ∀ σ > 0, σ * log r ≤ ζ * θ → ∀ᶠ A in atTop, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ δ : ℝ in 𝓝[>] 0,
    ∀ d ∈ Ioc 0 δ, ∀ n : ℕ, n * d ∈ Icc σ (2 * σ) → ∀ X, ∀ μ ≥ 0, X.Over (surface S j).const (surface S j).field → 𝓛.Wide δ A θ ζ μ (ζ * σ) X →
      𝓛.Balances y z θ η μ (prod S j (blocks d r n n) * X) := by
  refine (((𝓛.balances_small flat).and W.small).slack 1 2).step (2 * (720 * 13 ^ 8) ^ 2) 16 fun η ξ ζ _ _ _ _ x _ _ ⟨ζ', _, _, _, k, b, w⟩ θ p r l σ q o => ?_
  obtain ⟨τ, e, N, rfl, t, e0, he, e1, lo, hi, N1, xe⟩ := exists_errors ‹0 < η› ‹_› ‹_› x
  clear x
  have l : ζ'⁻¹ ≤ r := le_trans (by gcongr) l
  obtain ⟨r₁, w⟩ := w r l
  have o' : N * σ * log r ≤ ζ' * θ := by
    calc _ ≤ N * (ζ * θ) := by rw [mul_assoc]; gcongr N * ?_
      _ ≤ N * (ξ * ζ' * θ) := by gcongr; exact le_trans (b := ζ' * ζ') (by linarith) (by gcongr)
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right (hi.trans e1) (show 0 ≤ ζ' * θ by positivity)]
  have s₁ : σ ≤ N * σ := le_mul_of_one_le_left q.le N1
  have s₂ : N * σ ≤ θ := ((le_mul_of_one_le_right (by positivity) r₁).trans o').trans (mul_le_of_le_one_left p.le (by linarith))
  have q' := q.trans_le s₁
  filter_upwards [w σ q, w _ q', eventually_gt_atTop 0] with A w w' _
  filter_upwards [b θ p r l σ q (le_trans (by gcongr ?_ * _) o'), b θ p r l _ q' o', eventually_small (min e (e * σ))] with z b b' ⟨_, z₁⟩ y y0
  filter_upwards [b y y0, b' y y0, w, w', eventually_small (min e (e * σ))] with δ b b' w w' ⟨_, δ₁⟩ d D n m X μ _ x h
  have m' : (N * n : ℕ) * d ∈ Icc (N * σ) (2 * (N * σ)) := by
    rw [Nat.cast_mul, mul_assoc, mul_left_comm 2]; constructor <;> gcongr N * ?_; exacts [m.1, m.2]
  have := m.1; have := q.trans_le this
  obtain ⟨⟨f, w⟩, f', w'⟩ := And.intro (w d D n m) (w' d D _ m')
  have := q'.trans_le m'.1
  exact B.balances (w.mono (s₁.trans s₂) xe (by gcongr))
    (w'.mono s₂ xe (by rw [← mul_assoc ξ]; gcongr ?_ * ?_)) (h.mono le_rfl (by linarith) (by gcongr; linarith)) (f.mono fun _ => by gcongr)
    (f'.mono fun _ => by gcongr) x ((max_le z₁ δ₁).trans (by gcongr))
    (by push_cast; linarith [mul_le_mul_of_nonneg_right lo (q.trans_le m.1).le]) he.le (by linarith) ((b d D n m).mono le_rfl xe)
    ((b' d D _ m').mono le_rfl xe)

theorem HasBlocks.coarse : Moderate fun η ζ => ∀ H > 0, ∀ r ≥ ζ⁻¹, ∀ σ > 0, σ * log r ≤ ζ * H → ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ d : ℝ in 𝓝[>] 0,
    ∀ a s (n : ℕ), (∀ i, a i ∈ Icc (η * H) H) → Plain (ζ * σ) δ a s → σ ≤ n * d → blocks d r n n ≤ s → 𝓛.Balances y z (η * H) η (a 0 * a 1) (prod S j s) := by
  refine (((B.balances_wide flat W).trans W.wide).slack 256 2).step 8 2 fun η ξ ζ _ _ _ _ x _ _ ⟨ζ', _, _, _, k, ξ', _, _, b, w⟩ H p r l σ q o => ?_
  have : 0 < ξ' := by linarith
  obtain ⟨r₁, r₂, r₃⟩ := skew_small (ξ := ζ' / 8) l (by linarith) (by linarith)
  have s₁ : σ ≤ η ^ 2 / 8 * H := ((le_mul_of_one_le_right q.le r₂).trans o).trans (by gcongr; linarith)
  have s₂ : σ ≤ η / 16 * H := s₁.trans (by gcongr ?_ * _; nlinarith)
  have k₁ : ζ ≤ ξ' * η := le_trans (b := ζ' * ζ') (by linarith) (by gcongr; linarith)
  have k₂ : ζ ≤ ζ' / 2 := by nlinarith
  obtain ⟨A, b, w⟩ := ((b (η * H) (by positivity) r (le_trans (by gcongr; linarith) l) σ q (o.trans (by rw [← mul_assoc]; gcongr))).and
    (w H σ ⟨q, s₂.trans (mul_le_of_le_one_left p.le (by linarith))⟩)).exists
  filter_upwards [w, eventually_small σ] with δ w ⟨_, δ₁⟩
  filter_upwards [b] with z b y y0
  filter_upwards [b y y0, eventually_small δ] with d b D a s _ m P N seed
  obtain ⟨n, N, t, rfl⟩ := exists_seed seed N D.1 (D.2.trans δ₁)
  have P := (P.sub (plain_square (ζ := ζ' / 2 * σ) D r₁ r₃ (by nlinarith [N.2]))).mono (ζ' := ζ' * σ) (by nlinarith)
  have x' : ξ' * H ≤ η / 2 * H := by gcongr; nlinarith
  have m' (i) : a i - n * d ∈ Icc (ξ' * H) H := ⟨by linarith [(m i).1, N.2], by linarith [(m i).2, N.1]⟩
  have pos (i) : 0 < a i - n * d := lt_of_lt_of_le (by positivity) (m' i).1
  have pos' (i) : 0 < a i := by linarith [pos i, N.1]
  have near (i) : (1 - η / 4) * a i ≤ a i - n * d := by nlinarith [(m i).1, N.2]
  have := mul_pos (pos 0) (pos 1); have := mul_pos (pos' 0) (pos' 1)
  have b := b d ⟨D.1, le_rfl⟩ n N _ ((a 0 - n * d) * (a 1 - n * d)) (by positivity) (over_prod ..)
    (Wide.mono (μ := (a 0 - n * d) * (a 1 - n * d)) ((w _ t m' P).of_le D.2 D.1) (by gcongr; linarith) le_rfl le_rfl)
  rw [prod_add]
  refine (b.raise (τ := η / 2) (μ' := a 0 * a 1) ?_).mono le_rfl (by nlinarith)
  linarith [mul_le_mul (near 0) (near 1) (mul_nonneg (by linarith) (pos' 1).le) (pos 0).le, mul_nonneg (sq_nonneg η) this.le]

theorem HasBlocks.seeded : Moderate fun η ζ => ∀ H > 0, ∀ r ≥ ζ⁻¹, ∀ σ > 0, σ * log r ≤ ζ * H → ∀ᶠ z in 𝓝[>] 0, ∀ y > 0, ∀ᶠ δ in 𝓝[>] 0, ∀ a s,
    (∀ i, a i ∈ Icc (η * H) H) → Plain (ζ * σ) δ a s → HasSeed r σ s → 𝓛.Balances y z (η * H) η (a 0 * a 1) (prod S j s) := by
  refine (B.coarse flat W).mono fun η ζ _ _ _ _ h H p r l σ q o => ?_
  obtain ⟨δ', h, _, -⟩ := ((h H p r l σ q o).and (eventually_small 1)).exists
  filter_upwards [h] with z h y y0
  obtain ⟨d', (_ : 0 < d'), h⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (h y y0)
  filter_upwards [eventually_small δ', eventually_small d'] with δ k k' a s m P seed
  obtain ⟨d, D, n, N, seed⟩ := seed.exists_le P.scale_le
  exact h ⟨D.1, D.2.trans k'.2⟩ a s n m (P.mono le_rfl k.2) N seed

theorem HasBlocks.hasFrames : 𝓛.HasFrames where
  seeded := B.seeded flat W
  coarse := B.coarse flat W
  blocks := by
    refine ((B.seeded flat W).slack (4 * 128 ^ 2) 4).mono fun η ζ _ _ z _ ⟨ξ, _, _, _, k, h⟩ H p r l => ?_
    have x : ξ ≤ 1 := by linarith
    obtain ⟨r₁, r₂, -⟩ := skew_small (ξ := 1) l (by linarith [pow_le_one₀ (n := 4) (by positivity) x]) le_rfl
    have : 0 < log r := by linarith
    have key : 2 * ((1 + log r) / r) ≤ ξ ^ 2 / log r := by
      obtain ⟨t, q, e⟩ : ∃ t > 0, (t ^ 2) ^ 2 = r := ⟨√√r, by positivity, by rw [sq_sqrt, sq_sqrt] <;> positivity⟩
      have a : log r ≤ 4 * t := by simp only [← e, log_pow]; push_cast; linarith [log_le_sub_one_of_pos q]
      have b : 64 ≤ ξ ^ 2 * t ^ 2 := le_of_sq_le_sq (by rw [mul_pow, e]; nlinarith [(inv_le_iff_one_le_mul₀ z).1 l]) (by positivity)
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) this]
      calc _ ≤ 2 * (4 * t + 4 * t) * (4 * t) := by gcongr; linarith
        _ ≤ _ := by rw [← e]; linarith [mul_le_mul_of_nonneg_right b (sq_nonneg t)]
    filter_upwards [h H p r (le_trans (by gcongr) l) (ξ * H / log r) (by positivity) (by field_simp; rfl)] with z h y y0
    filter_upwards [h y y0, self_mem_nhdsWithin] with δ h (d : 0 < δ) n n' m m'
    refine h ![n * δ, n' * δ] _ (Fin.forall_fin_two.2 ⟨m, m'⟩) ((plain_blocks d r₁ n n').mono ?_) ⟨δ, d, min n n', ?_, ?_⟩
    · calc _ ≤ 2 * H * ((1 + log r) / r) := by gcongr ?_ * _; linarith [m.2, m'.2]
        _ ≤ _ := by linear_combination H * key
    · refine le_trans (b := η * H) ((div_le_self (by positivity) r₂).trans (by gcongr)) ?_
      obtain c | c := le_total n n' <;> simp [c, m.1, m'.1]
    · apply add_le_add <;> simp [Multiset.replicate_le_replicate]
  thin := by
    refine ((B.balances_wide flat W).trans ((moderate_le 3 2).trans (W.plain.and W.thin))).mono
      fun η ζ _ _ _ _ ⟨ξ, _, _, b, ξ', _, _, k, w, w'⟩ H p r l σ q o τ t => ?_
    have : 0 < ξ' := by linarith
    have : 0 < ξ := by linarith
    have k₁ : 3 * ξ' ≤ ξ * η := by nlinarith
    have k₂ : 3 * ξ' ≤ ξ := by nlinarith
    obtain ⟨-, r₂, -⟩ := skew_small (ξ := 1) l (by linarith) le_rfl
    have s₁ : σ ≤ H := ((le_mul_of_one_le_right q.le r₂).trans o).trans (mul_le_of_le_one_left p.le (by linarith))
    obtain ⟨A, b, _, a⟩ := ((b (η * H) (by positivity) r (le_trans (by gcongr) l) σ q (o.trans (by rw [← mul_assoc]; gcongr; linarith))).and
      ((eventually_gt_atTop 0).and (eventually_ge_atTop (H / ζ)))).exists
    filter_upwards [b] with z b y y0
    filter_upwards [b y y0, w H σ ⟨q, s₁⟩ A a, w' H p τ t (ξ' * σ) (by positivity) A a, eventually_small σ, eventually_small (ξ' * H), eventually_small ξ']
      with δ b w w' ⟨_, δ₁⟩ δ₂ δ₃ i a m a' m' X D s s₀ thin under ⟨_, x⟩ deg P seed tiny
    obtain ⟨d, c, _, N, seed⟩ := seed.exists_le tiny
    obtain ⟨n, N, t, rfl⟩ := exists_seed seed N c.1 (c.2.trans δ₁)
    have le : ξ' * H ≤ η * H := by gcongr; linarith
    have a0 : 0 ≤ a := le_trans (by positivity) m.1
    have a0' : 0 ≤ a' := le_trans (by positivity) m'.1
    have wide := wide_of_widens (c := ξ' * σ + ζ * σ) (a := a) i (fun V v => (w' i a ⟨le.trans m.1, m.2⟩ _ V thin under v).elim fun _ h => ⟨_, h.1.mul deg, by
      rw [mul_assoc, mul_comm D]; exact h.2⟩) (w i.rev a' ⟨le.trans m'.1, m'.2⟩ s · P) x.over (over_prod ..) δ₂.2 δ₃.2 a0 a0'
    have ov := x.over.mul (over_prod S j s)
    convert (b d c n N _ (a * a') (by positivity) ov (wide.mono le k₂ (by nlinarith))).mul ((over_prod ..).mul ov) (over_prod S j t) using 1
    simp only [prod_add]; ac_rfl

end RankTwoForms.Heights.Legs
