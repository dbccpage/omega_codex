import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.Progressions
import Gln.Reciprocity.FontaineMazur.Local.Infinity.Windows.Residue
import Gln.Reciprocity.FontaineMazur.Local.Lattice.Generation
import Gln.Reciprocity.FontaineMazur.Local.Lattice.BarycentreLaws

open Filter Topology CatZeroCone EuclideanCone FontaineMazurTheory.Traces FontaineMazurTheory.Fine FontaineMazurTheory.Window FontaineMazurTheory.Registers
open Real (exp log)
open FontaineMazurTheory.Local.Infinity.Poles (Ball)
open FontaineMazurTheory.Local.Lattice (levels)
open scoped NNReal RealInnerProductSpace
noncomputable section
namespace FontaineMazurTheory.Local.Infinity.Legs

variable {Λ : DepthSpace} {G : Ground Λ} [Registers G] {P : PrimeDepths Λ} {V : FieldDepths P ℚ} {X : FiltrationCone ℚ}
  (W : ReceivesPaths X G V) {Ω Ω' : Type} [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

open FontaineMazurTheory.Local.Lattice (bary totalSize)

variable (P) in
structure PrimeShell (c b y : ℝ) where
  Cell : Type
  [fintype : Fintype Cell]
  depth : Cell → Λ
  prime : Cell → ℕ
  apart : Depth.Apart Finset.univ depth
  total : exp (b + y - c) ≤ totalSize depth
  isPrime : ∀ k, (prime k).Prime
  odd : ∀ k, Odd (prime k)
  near : ∀ k, |log (prime k) - y| ≤ c
  pos : ∀ k, 0 < depth k
  le : ∀ k, depth k ≤ exp (b + c) • P (prime k)

attribute [instance] PrimeShell.fintype

variable {c b y : ℝ} {δ : Λ} {j n N r : ℕ}

theorem noise_norm_lowInfoSubWhole_le (n : ℕ) : ‖negFirstVariableNoise G (Ball n) Ω‖ ≤ √n := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [negFirstVariableNoise, Points.norm_sum_zero, Points.norm_neg_sq, Nat.card_zmod, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
  exact mul_le_of_le_one_right n.cast_nonneg (by linarith [Real.log_two_lt_d9])

theorem noise_relabel_lowInfoSubWhole_eq (σ : Equiv.Perm (Ω × Ω')) : G.points.relabel σ (negFirstVariableNoise G Ω Ω') = G.points.noise fun x => (σ.symm x).2 := by
  rw [negFirstVariableNoise, ← Points.noise_infoSubWhole_snd, Points.noise_relabel_infoSubWhole]

namespace PrimeShell
variable (s : PrimeShell P c b y)

variable (G) in
def centre (act : (Ball j)ˣ →* Equiv.Perm (Ω × Ω')) : G.points.Point (Ω × Ω') :=
  bary s.apart fun k => G.points.relabel (act (oddUnit j (s.prime k))) (negFirstVariableNoise G Ω Ω')

theorem total_pos : 0 < totalSize s.depth := (Real.exp_pos _).trans_le s.total

theorem prime_lt (lt : y + c < r * log 2) (k) : s.prime k < 2 ^ r := by
  rw [← Nat.cast_lt (α := ℝ), ← Real.log_lt_log_iff (Nat.cast_pos.2 (s.isPrime k).pos) (by positivity), Nat.cast_pow, Real.log_pow,
    Nat.cast_ofNat]
  linarith [abs_le.1 (s.near k)]

theorem norm_centre_le (act : (Ball j)ˣ →* Equiv.Perm (Ω × Ω')) : ‖s.centre G act‖ ≤ ‖negFirstVariableNoise G Ω Ω'‖ := by
  have eq (x : G.points.Point (Ω × Ω')) : dist x 0 = ‖x‖ :=
    (sq_eq_sq₀ dist_nonneg (EuclideanCone.norm_nonneg _)).1 (by rw [EuclideanCone.dist_sq_eq]; simp)
  rw [← eq, ← Lattice.bary_zero s.apart]
  exact Lattice.dist_bary_le s.apart (EuclideanCone.norm_nonneg _) fun k => by rw [eq, Points.norm_relabel]

variable {act : (Ball j)ˣ →* Equiv.Perm (Ball n × Ball N)}
  (cuts : ∀ k, CutsProgressions (spaced n N (2 ^ n)) (2 ^ n) (s.prime k) 100 fun x => ((act (oddUnit j (s.prime k))).symm x).2)
include cuts

theorem dist_centre_sq_le : dist (s.centre G act) (negFirstVariableNoise G _ _) ^ 2 ≤ 8 * (log 500 + y + c) := by
  have norm := pow_le_pow_left₀ (EuclideanCone.norm_nonneg _) (s.norm_centre_le (G := G) act) 2
  have eq : G.points.noise Prod.snd = negFirstVariableNoise G (Ball n) (Ball N) := G.points.noise_infoSubWhole_snd
  have : ‖negFirstVariableNoise G (Ball n) (Ball N)‖ ^ 2 - 4 * (log 500 + y + c) ≤ ⟪negFirstVariableNoise G _ _, s.centre G act⟫ := by
    refine Lattice.le_inner_bary s.apart s.total_pos (eq ▸ Lattice.noise_htLE_infoSubWhole _) fun k _ => ?_
    have p0 := (s.isPrime k).pos
    have h := (cutsProgressions_snd p0).dist_sq_le (cuts k) G.points
    rw [eq, ← noise_relabel_lowInfoSubWhole_eq, EuclideanCone.dist_sq_eq, Points.norm_relabel,
      show ((5 * s.prime k : ℕ) * (100 : ℕ) : ℝ) = 500 * s.prime k by push_cast; ring, Real.log_mul (by norm_num) (by positivity)] at h
    linarith [abs_le.1 (s.near k)]
  rw [dist_comm, EuclideanCone.dist_sq_eq]
  linarith

theorem le_inner_centre (c0 : 0 ≤ c) (room : y + c < N * log 2) {a l : ℝ} (wide : Wide X l (spaced n N (2 ^ n))) (above : b ≤ a) (period : l ≤ y)
    {z : G.points.Point (Ball n × Ball N)} (near : dist (legs W a l (spaced n N (2 ^ n))) z ≤ 1) (low : HtLE z.filt (exp (b + y - c))) :
    -⟪s.centre G act, legs W a l (spaced n N (2 ^ n))⟫ ≤ (5 * √n + 3 * √l) * √(c + log 100 + log (n + 1)) + 2 * √n + 2 := by
  have n0 := n.cast_nonneg (α := ℝ)
  have log0 : 0 ≤ log (n + 1) := Real.log_nonneg (by linarith)
  have log1 : log 2 ≤ log 100 := by gcongr; norm_num
  have log2 := Real.log_pos one_lt_two
  have test := Lattice.Generation.test s.apart s.total_pos low fun k => G.points.relabel (act (oddUnit j (s.prime k))) (negFirstVariableNoise G _ _)
  have each (k) : -((5 * √n + 3 * √l) * √(c + log 100 + log (n + 1)) + √n + 1) ≤
      (G.pairingAt (s.depth k)).pair z (G.points.relabel (act (oddUnit j (s.prime k))) (negFirstVariableNoise G _ _)) := by
    obtain ⟨t, card, few⟩ := (cuts k).residues
    have pos := s.pos k
    have h := wide.noise_neg_le_pair_legs W (a := a) (e := c + log 100 + log (n + 1)) (d := (n + 1 : ℝ) • s.depth k) (s.isPrime k)
      (shifts_digits ((s.prime_lt room k).trans_le (Nat.pow_le_pow_right two_pos (Nat.le_add_left ..))))
      (pos.trans_le (le_smul_of_one_le_left pos.le (by linarith)))
      ((smul_le_smul_of_nonneg_left (s.le k) (by positivity)).trans <| by
        rw [smul_smul]
        refine smul_le_smul_of_nonneg_right ?_ (P.nonneg _)
        nth_rw 1 [← Real.exp_log (Nat.cast_add_one_pos n), ← Real.exp_add]
        exact Real.exp_le_exp.2 (by linarith))
      (by linarith [abs_le.1 (s.near k)]) (by push_cast; linarith) (cuts k).uniform
      ((Scale.log_natCast_mono card).trans (by push_cast; linarith)) few
    have norm := (G.points.norm_relabel (act (oddUnit j (s.prime k))) _).trans_le (noise_norm_lowInfoSubWhole_le (G := G) n)
    rw [← noise_relabel_lowInfoSubWhole_eq] at h
    generalize G.points.relabel (act (oddUnit j (s.prime k))) (negFirstVariableNoise G _ _) = x at h norm
    generalize legs W a l (spaced n N (2 ^ n)) = w at h near
    have swap := (G.pairingAt (s.depth k)).pair_le_pair_add (((n + 1 : ℕ) : ℝ≥0) • w) x
    rw [Lattice.Generation.pair_smul pos.le n.succ_pos, Points.Pairing.smul_pair] at swap
    push_cast at swap
    have h1 : (G.pairingAt ((n + 1 : ℝ) • s.depth k)).pair x w ≤ (G.pairingAt (s.depth k)).pair w x + 1 :=
      le_of_mul_le_mul_left (by linarith [(Real.le_sqrt (EuclideanCone.norm_nonneg _) n0).1 norm]) (Nat.cast_add_one_pos n)
    have h2 := (le_of_abs_le ((G.pairingAt (s.depth k)).abs_pair_sub_le_left w z x)).trans (mul_le_mul norm near dist_nonneg (by positivity))
    linarith [mul_le_mul_of_nonneg_right norm (Real.sqrt_nonneg (c + log 100 + log (n + 1)))]
  have sum := Finset.sum_le_sum (s := .univ) fun k _ => mul_le_mul_of_nonneg_left (each k) (Lattice.share_nonneg s.apart k)
  rw [← Finset.sum_mul, Lattice.sum_share s.total_pos] at sum
  have move := (G.points.innerPairing.abs_pair_sub_le_right (s.centre G act) _ z).trans
    (mul_le_mul ((s.norm_centre_le act).trans (noise_norm_lowInfoSubWhole_le n)) near dist_nonneg (by positivity))
  rw [Points.innerPairing_pair, Points.innerPairing_pair, EuclideanCone.inner_comm _ z, abs_le] at move
  rw [← centre] at test
  linarith [div_le_one_of_le₀ s.total s.total_pos.le]

end PrimeShell

variable (G P) in
def HasShells (δ : Λ) (c : ℝ) : Prop := ∀ b : ℝ, ∃ s : ∀ y, c ≤ y → PrimeShell P c b y,
  ∀ {n j N : ℕ}, n ≤ j → ∀ (act : (Ball j)ˣ →* Equiv.Perm (Ball n × Ball N)) {y y'} (h h'),
    c * log (j + 3) ≤ y → c * log (j + 3) ≤ y' → (G.pairingAt (exp b • δ)).gap ((s y h).centre G act) ((s y' h').centre G act) ≤ c

theorem one_le_log_add_three (j : ℕ) : 1 ≤ log (j + 3) :=
  (Real.le_log_iff_exp_le (by positivity)).2 (by linarith [Real.exp_one_lt_d9, j.cast_nonneg (α := ℝ)])

theorem eventually_near_low (c : ℝ) : ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∀ {a l b : ℝ}, Wide X l (spaced n N (2 ^ n)) → b ≤ a → a + l ≤ b + N / 4 →
    ∃ z, dist (legs W a l (spaced n N (2 ^ n))) z ≤ 1 ∧ HtLE z.filt (exp (b + N / 2 - c)) := by
  obtain ⟨θ, θ0, rate⟩ := exists_rate W
  have linear {θ : ℝ} (pos : 0 < θ) : ∀ᶠ N : ℕ in atTop, 2 * N ≤ exp (N / 8 * θ) := tendsto_natCast_atTop_atTop.eventually <|
    ((isLittleO_pow_exp_pos_mul_atTop 1 (b := θ / 8) (by positivity)).const_mul_left 2).eventuallyLE.mono fun x h =>
      show 2 * x ≤ exp (x / 8 * θ) by simpa [div_mul_comm] using (Real.le_norm_self _).trans h
  have top := Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_div_const (show (0 : ℝ) < 8 by norm_num))
  filter_upwards [top.eventually rate, top.eventually_ge_atTop (2 * exp c), linear θ0, linear one_pos,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ)] with N rate big h1 h2 N1 n le a l b wide above below
  simp only [Function.comp_apply, ← Real.exp_mul, mul_neg, Real.exp_neg, mul_one] at rate big h2
  obtain ⟨z, near, low⟩ := rate wide (fun x => by
    obtain ⟨e, he⟩ := exists_digits (Eq.refl (n + N))
    obtain ⟨v0, v1⟩ := value_mem_range (e x)
    rw [← he, abs_of_nonneg (by positivity)]
    calc _ ≤ (2 : ℝ) ^ (n + N) := mod_cast v1.le
      _ ≤ exp 1 ^ (n + N) := by gcongr; linarith [Real.add_one_le_exp 1]
      _ ≤ _ := by rw [← Real.exp_nat_mul, Real.exp_le_exp]; push_cast; linarith [(Nat.cast_le (α := ℝ)).2 le]) a
  refine ⟨z, near.trans (mul_inv_le_one_of_le₀ (by linarith) (by positivity)), low.mono ?_⟩
  grw [inv_le_one_of_one_le₀ (by linarith), sub_le_self _ (Real.exp_pos a).le, below,
    show b + N / 2 - c = N / 8 + (b + N / 4) + (N / 8 - c) by ring, Real.exp_add _ (_ - c), Real.exp_sub,
    ← (le_div_iff₀ (Real.exp_pos c)).2 big, Real.exp_add (N / 8)]
  exact le_of_eq (by ring)

theorem HasShells.eventually (h : HasShells G P δ c) (c0 : 0 < c) : ∀ᶠ N : ℕ in atTop, ∀ n ≤ N, ∀ b, ∃ u : G.points.Point (Ball n × Ball N),
    ‖u‖ ≤ √n ∧ (G.pairingAt (exp b • δ)).gap u (negFirstVariableNoise G _ _) ≤
      2 * c + √(8 * log (100 * 100)) + √(8 * (log 500 + c * log (n + 9 * c * log N + 4) + c)) ∧
    ∀ a l, 0 ≤ l → b ≤ a → a + l ≤ b + N / 4 →
      -⟪u, legs W a l (spaced n N (2 ^ n))⟫ ≤ (5 * √n + 3 * √l) * √(c + log 100 + log (n + 1)) + 2 * √n + 2 := by
  filter_upwards [eventually_near_low W c, tendsto_natCast_atTop_atTop.eventually_ge_atTop (3 : ℝ),
    tendsto_natCast_atTop_atTop.eventually (Real.isLittleO_log_id_atTop.const_mul_left (9 * c)).eventuallyLE] with N low N3 large n le b
  replace large : 9 * c * log N ≤ N := by simpa using (Real.le_norm_self _).trans large
  have ge (j : ℕ) : c ≤ c * log (j + 3) := le_mul_of_one_le_right c0.le (one_le_log_add_three j)
  have cN : c ≤ c * log N := (ge 0).trans (by gcongr; simpa using N3)
  have first : c * log ((n + N : ℕ) + 3) ≤ c * (2 * log N) := by
    rw [show 2 * log N = log (N ^ 2) by simp, Nat.cast_add]
    gcongr
    nlinarith [(Nat.cast_le (α := ℝ)).2 le]
  obtain ⟨r, rN, r1, r2⟩ : ∃ r ≤ N, 9 * c * log N ≤ r ∧ r < 9 * c * log N + 1 :=
    ⟨_, Nat.ceil_le.2 large, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
  have second : c * log ((n + r : ℕ) + 3) ≤ c * log ((n + N : ℕ) + 3) := by gcongr
  have two (j : ℕ) := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le j.cast_nonneg
  have half : c ≤ N / 2 := by linarith
  have room : N / 2 + c < N * log 2 := by linarith [two N]
  obtain ⟨s, same⟩ := h b
  obtain ⟨act, cuts⟩ := exists_action n (le_refl N)
  obtain ⟨act', cuts'⟩ := exists_action n rN
  replace cuts {y} (s : PrimeShell P c b y) (lt : y + c < N * log 2) (k) := cuts _ (s.odd k) (s.prime_lt lt k).le
  replace cuts' {y} (s : PrimeShell P c b y) (lt : y + c < r * log 2) (k) := cuts' _ (s.odd k) (s.prime_lt lt k).le
  refine ⟨(s _ half).centre G act, (PrimeShell.norm_centre_le ..).trans (noise_norm_lowInfoSubWhole_le n), ?_, fun a l l0 above below => ?_⟩
  · have h1 := same (Nat.le_add_right ..) act half (ge _) (by linarith) le_rfl
    have h2 : dist ((s _ (ge (n + N))).centre G act) ((s _ (ge (n + N))).centre G act') ≤ √(8 * log (100 * 100)) :=
      Lattice.dist_bary_le _ (by positivity) fun k => by
        rw [noise_relabel_lowInfoSubWhole_eq, noise_relabel_lowInfoSubWhole_eq]
        exact Real.le_sqrt_of_sq_le ((cuts _ (by linarith) k).dist_sq_le (cuts' _ (by linarith [two r]) k) G.points)
    have h3 := same (Nat.le_add_right ..) act' (ge _) (ge _) second le_rfl
    have h4 : _ ≤ √(8 * (log 500 + c * log (n + 9 * c * log N + 4) + c)) := Real.le_sqrt_of_sq_le <|
      ((s _ (ge (n + r))).dist_centre_sq_le (G := G) (cuts' _ (by linarith [two r]))).trans
        (by gcongr 8 * (_ + c * log ?_ + c); push_cast; linarith)
    rw [dist_comm] at h4
    refine ((Points.Pairing.gap_triangle ..).trans (add_le_add h1
      ((Points.Pairing.gap_le_gap_add_dist ..).trans (add_le_add h3 (add_le_add h2 h4))))).trans_eq (by ring)
  have wide : Wide X l (spaced n N (2 ^ n)) := ((wide_value l0 (by linarith)).const_mul (by positivity)).add_left (value n)
  obtain ⟨z, near, low⟩ := low n le wide above below
  exact (s _ half).le_inner_centre W (cuts _ room) c0.le room wide above (by linarith) near low

theorem HasShells.hasWindowTests_of_hasShells (h : HasShells G P δ c) (c0 : 0 < c) : HasWindowTests W δ := fun n N long => .of_forall fun b => by
  have mono {f g : ℕ → ℝ} (small : levels.Small g) (le : ∀ᶠ k in atTop, f k ≤ g k) : levels.Small f :=
    fun ε pos => (le.and (small ε pos)).mono fun _ h => h.1.trans h.2
  have top : Tendsto N atTop atTop := tendsto_atTop_mono' _ (long.le.mono fun _ h => h.2) tendsto_id
  have point (k) : Nonempty (G.points.Point (Ball (n k) × Ball (N k))) := ⟨0⟩
  obtain ⟨u, hu⟩ := skolem.1 (((top.eventually (h.eventually W c0)).and long.le).mono fun k h => h.1 (n k) (by omega) (b k))
  have const := levels.small_const
  refine ⟨u, long.low.imp fun C small => mono small (hu.mono fun k h => ?_), ?_, fun a l bounded range => ?_⟩
  · exact sub_le_sub_right ((Real.le_sqrt (EuclideanCone.norm_nonneg _) (Nat.cast_nonneg _)).1 h.1) _
  · have small := ((long.low.add (long.high.const_mul (9 * c))).add (const 4).bounded).small_log fun k => by positivity
    exact mono ((levels.short_const _).add ((((const (log 500)).add (small.const_mul c)).add (const c)).const_mul 8).short_sqrt)
      (hu.mono fun k h => pow_le_pow_left₀ (Points.Pairing.gap_nonneg ..) h.2.1 2)
  have short := ((const (c + log 100)).add ((long.low.add (const 1).bounded).small_log fun k => by positivity)).short_sqrt
  refine mono (((((short.mul_sqrt long.low).const_mul 5).add ((short.mul_sqrt bounded).const_mul 3)).add
    (long.low.small_sqrt.const_mul 2)).add (const 2)) ?_
  filter_upwards [hu, range] with k h ⟨l0, above, below⟩
  linarith [h.2.2 _ _ l0 above below]

end FontaineMazurTheory.Local.Infinity.Legs
