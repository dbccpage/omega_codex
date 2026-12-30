import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.ChebyshevIdentity
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.SquareFrameLattice

namespace FormsAsCovers.Graph.Base
open GaussianFoundations Maass Grand Grand.𝔸 Grand.Scalar Real Filter Topology Finset GraphBandOrders FarCycle
open GaussianFoundations.Motives (Qbar)
open scoped Matrix

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n : ℕ} {φ : Exponent n} {θ : ℝ → ℝ} {ε : ℝ} {K : Type} [Field K] [NumberField K]

theorem hasLogs_primes (e : K →+* Qbar) (w : Nat.Primes →₀ ℝ) :
    HasLogs e (w.sum fun p a => a • Weil.logs ((p : ℕ) : K)) (powers τ w.support (fun p => (p : ℕ)) w) := by
  simpa [Finsupp.sum] using hasLogs_powers (τ := τ) (e := e) w.support (fun p => ((p : ℕ) : K)) w

theorem on_primeProd (W : AllFields τ L) (w) : On ∅ (primeProd W w).1.graph := (hasLogs_primes (Rat.castHom _) w).on_number

theorem bdl_graph_primeProd (W : AllFields τ L) (w) : Bdl (primeProd W w).1.graph := (hasSize_zero.1 (hasLogs_primes (Rat.castHom _) w).hasSize).1

theorem size_zpow (W : AllFields τ L) (c : ℚ) (δ : ℝ) : W.Size (δ • W.size c) fun i => (c : Qbar) ^ rounding τ δ i := by
  have pos (c : ℚ) {δ : ℝ} (p : 0 < δ) : W.Size (δ • W.size c) fun i => (c : Qbar) ^ rounding τ δ i :=
    (AllFields.SizeOn.pow (c : Qbar) (ratio_rounding p)).congr (((tendsto_rounding δ).eventually_const_lt p).mono fun i l => by
      rw [← zpow_natCast, Int.toNat_of_nonneg (not_lt.1 fun k => l.not_ge (div_nonpos_of_nonpos_of_nonneg (mod_cast k.le) (by simp)))])
  obtain p | rfl | p := lt_trichotomy 0 δ
  · exact pos c p
  · rw [zero_smul]; exact (AllFields.SizeOn.const 1).congr ((rounding_add (τ := τ) 0 0).mono fun i e => by simp at e; simp [e])
  have := pos c⁻¹ (neg_pos.2 p)
  rw [Rat.cast_inv, W.size_rat_inv, neg_smul_neg] at this
  refine this.congr (((rounding_add (τ := τ) 0 0).and (rounding_add δ (-δ))).mono fun i e => ?_)
  simp only [add_zero, add_neg_cancel] at e
  rw [inv_zpow']; congr 1; omega

theorem twistHt_primeProd (W : AllFields τ L) (w : Nat.Primes →₀ ℝ) :
    Grand.Theta.twistHt (w.sum fun p a => (a * log (p : ℕ)) • (W.splitting.div p - W.infty)) (primeProd W w).1.graph = 0 := by
  have F : RankTwoForms.Planes.Frame W (.N τ) := Classical.arbitrary _
  have size (c : Nat.Primes → ℚ) (S : Finset _) : W.Size (∑ p ∈ S, w p • W.size (c p)) fun i => ∏ p ∈ S, (c p : Qbar) ^ rounding τ (w p) i := by
    induction S using Finset.cons_induction with
    | empty => exact .const 1
    | cons p S _ h => simpa only [sum_cons, prod_cons] using (size_zpow W _ _).mul h
  have inv := size (fun p => ((p : ℕ) : ℚ)⁻¹) w.support
  simp only [Rat.cast_inv, W.size_rat_inv, smul_neg, sum_neg_distrib] at inv
  have ne (p : Nat.Primes) := p.2.ne_zero
  have := F.deg_scalar (size (fun p => (p : ℕ)) w.support) inv fun i => by simp [← prod_mul_distrib, ← mul_zpow, ne, -inv_zpow']
  simp only [Rat.cast_natCast, W.size_prime] at this
  rw [Grand.Theta.twistHt, primeProd, (hasLogs_primes (Rat.castHom _) w).val_eq F]
  simp only [Grand.powers, ne_eq, Nat.cast_eq_zero, ne, not_false_eq_true, filter_true]
  rw [this, Finsupp.sum, ← sum_neg_distrib, ← sum_sub_distrib, sum_eq_zero fun _ _ => by module]; simp

theorem deg_primes_le (S : Finset Nat.Primes) (a : Nat.Primes → ℝ) : Weil.deg |∑ p ∈ S, a p • Weil.logs ((p : ℕ) : K)| ≤ 2 * ∑ p ∈ S, |a p| * log (p : ℕ) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons p S _ h => grw [sum_cons, sum_cons, Weil.deg_abs_add, h, Weil.deg_abs_smul, deg_logs_nat]; linarith

theorem sqLen_bar (v : Fin n → ℤ) : sqLen (bar v) = sqLen v := sum_congr rfl fun _ _ => by unfold bar; split <;> simp

theorem eventually_sum_logs {z : (Fin n → ℤ) → K} (norm : ∀ v, z v * z (bar v) = sqLen v) {f : (Fin n → ℤ) → ℝ}
    (even : ∀ v, f (bar v) = f v) (null : ∀ v, sqLen v = 0 → f v = 0) {T : Finset _} (sym : ∀ v ∈ T, bar v ∈ T) {y : K} (ne : y ≠ 0) :
    ∀ᶠ S : Finset Nat.Primes in atTop, ∑ v ∈ T, f v • Weil.logs (z v * y) =
      (∑ v ∈ T, f v) • Weil.logs y + ∑ p ∈ S, ((∑ v ∈ T, f v * (sqLen v).factorization p) / 2) • Weil.logs ((p : ℕ) : K) := by
  filter_upwards [T.eventually_all.2 fun v _ => eventually_imp_distrib_left.2 (eventually_factors (m := sqLen v))] with S h
  have swap : ∑ v ∈ T, f v • Weil.logs (z (bar v) * y) = ∑ v ∈ T, f v • Weil.logs (z v * y) := sum_nbij' bar bar sym sym (by simp) (by simp) (by simp [even])
  refine smul_right_injective _ (two_ne_zero' ℝ) ?_
  beta_reduce; nth_rw 1 [two_smul, ← swap]
  simp only [sum_div, sum_smul]
  rw [sum_comm, ← sum_add_distrib, ← sum_add_distrib, smul_sum]
  refine sum_congr rfl fun v m => ?_
  obtain k | k := eq_or_ne (sqLen v) 0; simp [null v k]
  obtain ⟨a, b⟩ := mul_ne_zero_iff.1 ((norm v).trans_ne (mod_cast k))
  have e := Weil.logs_mul a b
  rw [norm, ← h v m k, Nat.cast_prod, Weil.logs_prod fun p _ => by simp [p.2.ne_zero]] at e
  simp only [Nat.cast_pow, Weil.logs_pow] at e
  simp only [mul_div_right_comm, mul_smul, ← smul_sum, e, Weil.logs_mul a ne, Weil.logs_mul b ne]; module

theorem exists_chebyshev : ∃ C, ∀ t (T : Finset Nat.Primes), ∑ p ∈ T, log (p : ℕ) / (p : ℕ) * exp (-|t - log (p : ℕ)|) ≤ C := by
  have s : Summable fun m : ℤ => exp (-|(m : ℝ)|) := .of_nat_of_neg (by simpa using summable_exp_neg_nat) (by simpa using summable_exp_neg_nat)
  refine ⟨log 4 * exp 1 * (exp 1 * ∑' m : ℤ, exp (-|(m : ℝ)|)), fun t T => ?_⟩
  grw [← sum_fiberwise_of_maps_to fun p => mem_image_of_mem fun p : Nat.Primes => ⌊log (p : ℕ) - t⌋,
    ← s.sum_le_tsum (T.image fun p : Nat.Primes => ⌊log (p : ℕ) - t⌋) fun _ _ => by positivity, mul_sum, mul_sum]
  refine sum_le_sum fun m _ => ?_
  grw [← Integers.sum_primesIn_le 1 (m + t), sum_mul]
  simp only [Int.floor_eq_iff]
  refine (sum_le_sum fun p k => ?_).trans (sum_le_sum_of_subset_of_nonneg (fun p k => Integers.mem_primesIn.2 (by grind)) fun _ _ _ => by positivity)
  rw [← exp_add]; gcongr _ * exp ?_; grind

variable [HasField n] [NeZero n]

theorem tendsto_site (H : FarHeight W n) (t) : Tendsto (fun k => Weil.deg |Weil.logs ((H.dir k).site t)| / H.unit k) H.𝒰 (𝓝 0) := by
  obtain ⟨⟨N, z⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) t
  choose u e using h
  replace e : N • t = fun i => (u i : ℚ) := funext fun i => (e i).symm
  obtain ⟨A, pos, le⟩ := SmallDir.deg_logs_le n
  have r := (tendsto_pow_atTop (NeZero.ne n)).comp H.tendsto_side
  have lim := ((r.const_div_atTop (log N + 2 + log⁺ ‖N • t‖ + A)).add (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp r)).const_mul 2
  rw [add_zero, mul_zero] at lim
  refine squeeze_zero (fun k => div_nonneg (Weil.deg_nonneg (abs_nonneg _)) (H.unit_pos k).le) (fun k => (div_le_iff₀ (H.unit_pos k)).2 ?_) lim
  have one := H.one_le_excess k; have X := (H.dir k).one_le
  have a := le (H.dir k) _ ((H.dir k).site_mem u)
  have b := height_le_log_add_height_smul (nonZeroDivisors.ne_zero z) ((H.dir k).site t)
  have c : log⁺ (NumberField.house ((H.dir k).site (N • t))) ≤ H.excess k + log⁺ ‖N • t‖ :=
    (posLog_le_posLog (by linarith [NumberField.house_nonneg ((H.dir k).site (N • t))]) (((H.dir k).house_le _).trans
      (mul_le_mul_of_nonneg_left (div_le_self (norm_nonneg _) X) (exp_pos _).le))).trans (posLog_mul.trans (by simp [posLog, (H.excess_pos k).le]))
  rw [← e, deg_abs_logs] at a; rw [← map_zsmul] at b
  simp only [Function.comp, id, ← add_div, FarHeight.unit, deg_abs_logs, log_pow]
  rw [mul_assoc, ← mul_assoc (_ / _), div_mul_cancel₀ _ (by positivity)]
  nlinarith [log_intCast_nonneg N, posLog_nonneg (x := ‖N • t‖), mul_nonneg n.cast_nonneg (log_nonneg X)]

theorem eventually_site_ne [RankOne n] (H : FarHeight W n) {t} (ne : t ≠ 0) : ∀ᶠ k in H.𝒰, (H.dir k).site t ≠ 0 := by
  filter_upwards [H.site_mult, (tendsto_sites H _ (H.eventually_covers (Test.mirror (Chain.origin n)))).eventually_ne (b₂ := 0) (by simp)] with k e z zero
  obtain ⟨u, z, -⟩ := exists_ne_zero_of_sum_ne_zero (div_ne_zero_iff.1 z).1
  obtain ⟨c, q⟩ := (finrank_eq_one_iff_of_nonzero' (K := Fld n) ((restrictionCoordinates n).symm t) (by simpa)).1 (by simp [RankOne.out n]) ((restrictionCoordinates n).symm u)
  specialize e c (restrictionCoordinates n ((restrictionCoordinates n).symm t))
  rw [mult_restrictionCoordinates, q] at e; simp [zero] at e; simp [e] at z

namespace HasProfile
variable (h : HasProfile φ θ)
include h

theorem continuous : Continuous θ := by
  obtain ⟨g, F, -, -, -, -, e⟩ := h
  obtain ⟨_, -, d⟩ := exists_theta_deriv F (.refl ℝ _)
  rw [funext e]; exact (continuous_iff_continuousAt.2 (d · |>.continuousAt)).comp (continuous_add_const _)

theorem decay (c : ℝ) : ∃ C, ∀ σ, |θ σ| ≤ C * exp (c * σ) := by
  obtain ⟨g, F, G, -, b, -, e⟩ := h
  obtain ⟨C, l⟩ := b.decay c
  exact ⟨C * exp (c * log (absDet g)), fun σ => by grw [e, l, mul_add, exp_add]; linarith⟩

theorem tails (p : 0 < ε) : ∃ R, ∀ t (T : Finset Nat.Primes), (∀ p ∈ T, R ≤ |t - log (p : ℕ)|) → ∑ p ∈ T, |θ (t - log (p : ℕ))| * log (p : ℕ) ≤ ε * exp t := by
  obtain ⟨A, a⟩ := h.decay 3; obtain ⟨B, b⟩ := h.decay (-1); obtain ⟨C, c⟩ := exists_chebyshev
  obtain ⟨R, l⟩ := ((tendsto_exp_neg_atTop_nhds_zero.mul_const ((|A| + |B|) * C)).eventually_le_const (u := ε) (by simpa)).exists
  refine ⟨R, fun t T far => ?_⟩
  grw [← l, ← c t T, mul_sum, mul_sum, sum_mul]
  refine sum_le_sum fun p m => ?_
  have k : |θ (t - log (p : ℕ))| ≤ (|A| + |B|) * exp (-R + -|t - log (p : ℕ)| + (t - log (p : ℕ))) := by
    specialize far p m
    obtain s | s := le_total (t - log (p : ℕ)) 0
    · grw [a]; gcongr ?_ * exp ?_ <;> grind
    · grw [b]; gcongr ?_ * exp ?_ <;> grind
  grw [k, exp_add, exp_add, exp_sub, exp_log (Integers.prime_pos p)]; exact le_of_eq (by ring)

variable [RankOne n] [Graph.IsGauss (Fld n)]

theorem exists_windows (H : FarHeight W n) : ∃ (C : ℝ) (t : _), ∀ᶠ k in H.𝒰, ∃ T, Covers (H.side k) T φ.val ∧ ∀ (w : Nat.Primes →₀ ℝ) a,
    (∀ S : Finset Nat.Primes, ∑ p ∈ S, |w p - if Splits n p then θ (log (H.side k ^ n) - log (p : ℕ)) else 0| * log (p : ℕ) ≤ a) →
    Weil.deg |(w.sum fun p a => a • Weil.logs ((p : ℕ) : H.K k)) - (H.dir k).scalar 0 T φ.val| ≤
      2 * a + C * (1 + exp (3 / 4 * log (H.side k ^ n)) + Weil.deg |Weil.logs ((H.dir k).site t)|) := by
  obtain ⟨g, F, G, s, b, e, prof⟩ := h
  obtain ⟨z, t, inj, norm, val⟩ := s.exists_lattice
  obtain ⟨A, a⟩ := b.exists_sum_le (by have := gauss_cases n; rw [field_degree_eq] at this; omega)
  obtain ⟨B, bound⟩ := b.decay 0
  refine ⟨2 + 2 * |A| * exp (3 / 4 * log (absDet g)) + |B|, t, ?_⟩
  filter_upwards [eventually_field H, H.site_mult, H.eventually_covers φ.val, eventually_site_ne H (t := t) fun e => one_ne_zero (inj (by simp [e]))]
    with k ⟨f, emb⟩ lin covers ne
  obtain ⟨range, val⟩ := val F b.radial _ (H.side_pos k)
  rw [← e] at range val
  set σ := log (H.side k ^ n) + log (absDet g) with hσ
  obtain ⟨u, sum, l⟩ := exists_summable b.zero (.refl ℝ _) 0 σ
  obtain ⟨T₀, large⟩ := eventually_atTop.1 ((eventually_ge_atTop ((H.window k).preimage _ inj.injOn)).and ((eventually_window F σ).and
    ((Tendsto.abs (sum.of_norm_bounded (f := weight F σ) (by simpa [weight] using l σ le_rfl)).hasSum).eventually_le_const (u := |B| + 1)
      ((bound σ).trans_lt (by simp; grind)))))
  obtain ⟨T, sym, sub⟩ : ∃ T, (∀ v ∈ T, bar v ∈ T) ∧ T₀ ⊆ T := ⟨T₀ ∪ T₀.image bar,
    fun v m => (mem_union.1 m).elim (fun m => mem_union_right _ (mem_image_of_mem _ m)) fun m => by obtain ⟨u, k, rfl⟩ := mem_image.1 m; simp [k], subset_union_left⟩
  obtain ⟨sub, near, small⟩ := large T sub
  refine ⟨T.image fun v => mult n (z v) *ᵥ t, fun u l q => ?_, fun w c close => ?_⟩
  · obtain ⟨v, rfl⟩ := range u q; exact mem_image_of_mem _ (sub (mem_preimage.2 (covers _ l q)))
  obtain ⟨S, eq, supp⟩ := ((eventually_sum_logs (z := (f <| z ·)) (fun v => by simp [← map_mul, norm, cast_sqLen]) (f := weight F σ)
    (fun v => b.weight_eq (by rw [sqLen_bar])) (fun _ => b.weight_zero) sym ne).and (eventually_ge_atTop w.support)).exists
  have site c : (H.dir k).site (mult n c *ᵥ t) = f c * (H.dir k).site t := (H.e k).injective (by rw [lin, ← emb, map_mul]; rfl)
  replace eq : (H.dir k).scalar 0 (T.image fun v => mult n (z v) *ᵥ t) φ.val = _ := .trans (by
    rw [SmallDir.scalar, sum_image inj.injOn]; simp only [val, site, zero_add]; rfl) eq
  have tri : ∑ p ∈ S, |w p - (∑ v ∈ T, weight F σ v * (sqLen v).factorization p) / 2| * log (p : ℕ) ≤ c + A * exp (3 / 4 * σ) + 1 := by
    refine le_trans ?_ (add_le_add_three (close S) (a σ S) (near S))
    simp only [← sum_add_distrib, ← add_mul]
    gcongr with p
    simp only [Splits, field_degree_eq, prof, sub_add_eq_add_sub, ← hσ]
    rw [abs_sub_comm (orderSum ..)]; exact dist_triangle4 (α := ℝ) ..
  rw [eq, w.sum_of_support_subset supp _ (by simp), sub_add_eq_sub_sub_swap, ← sum_sub_distrib, sub_eq_add_neg]
  simp only [← sub_smul]
  have pos := Weil.deg_nonneg (abs_nonneg (Weil.logs ((H.dir k).site t)))
  grw [Weil.deg_abs_add, deg_primes_le, tri, abs_neg, Weil.deg_abs_smul, small, hσ, mul_add (3 / 4), exp_add]
  have x := exp_pos (3 / 4 * log (H.side k ^ n)); have y := exp_pos (3 / 4 * log (absDet g))
  linarith [mul_le_mul_of_nonneg_right (le_abs_self A) (mul_pos x y).le, mul_nonneg (abs_nonneg A) y.le, mul_nonneg (mul_nonneg (abs_nonneg A) y.le) pos, abs_nonneg B,
    mul_nonneg (abs_nonneg B) x.le]

theorem exists_scalar (H : FarHeight W n) {w : ℕ → Nat.Primes →₀ ℝ} (near : ∀ᶠ k in H.𝒰, ∀ T : Finset Nat.Primes,
    ∑ p ∈ T, |w k p - if Splits n p then θ (log (H.side k ^ n) - log (p : ℕ)) else 0| * log (p : ℕ) ≤ ε * H.side k ^ n) :
    ∃ z : Auto H.world, On ∅ z.1.graph ∧ (matrixClass z / H.rho 0 φ).Size (2 * ε) 0 ∧ H.limit.To (fun k => (primeProd W (w k)).1.graph) z.1.graph := by
  obtain ⟨C, t, k⟩ := h.exists_windows H
  obtain ⟨T, k⟩ := k.choice
  have v := k.mono fun _ => And.left
  have x := H.origin.isNumber φ.val v fun _ => hasLogs_powers ..
  have pos : 0 ≤ ε := near.exists.elim fun k h => nonneg_of_mul_nonneg_left (h ∅) (pow_pos (H.side_pos k) n)
  have r := (tendsto_pow_atTop (NeZero.ne n)).comp H.tendsto_side
  have mid : Tendsto (fun k => exp (3 / 4 * log (H.side k ^ n)) / H.unit k) H.𝒰 (𝓝 0) :=
    squeeze_zero (fun k => (div_pos (exp_pos _) (H.unit_pos k)).le) (fun k => by
      have p := pow_pos (H.side_pos k) n
      grw [← H.le_unit, Function.comp, Function.comp, mul_comm, ← rpow_def_of_pos p, ← rpow_sub_one p.ne']; norm_num)
      ((tendsto_rpow_neg_atTop (y := 1 / 4) (by simp)).comp r)
  obtain ⟨y, size⟩ := (fun l : ∀ δ > 0, ∀ᶠ k in H.𝒰, Weil.deg |((w k).sum fun p a => a • Weil.logs ((p : ℕ) : H.K k)) - (H.dir k).scalar 0 (T k) φ.val| ≤ (2 * ε + δ) * H.unit k =>
    have y : H.IsNumber _ _ := ⟨fun k => hasLogs_primes (H.e k) (w k), x.bounded.elim fun s b => ⟨2 * ε + 1 + s, ((l 1 one_pos).and b).mono fun k h => by
      rw [add_mul, ← sub_add_cancel (Finsupp.sum ..) ((H.dir k).scalar 0 (T k) φ.val)]; exact (Weil.deg_abs_add ..).trans (add_le_add h.1 h.2)⟩⟩
    And.intro y (y.size_div x l)) fun δ p => by
    filter_upwards [k, near, ((((H.tendsto_unit.const_div_atTop 1).add mid).add (tendsto_site H t)).const_mul C).eventually_le_const (u := δ) (by simpa)] with k a b l
    rw [← add_div, ← add_div, mul_div, div_le_iff₀ (H.unit_pos k)] at l
    grw [a.2 _ _ b, l, H.le_unit]; linarith
  exact ⟨_, y.on_number, (size.trans (H.origin.size_number_div φ.val v x.logs)).mono (by simp) (by simp), y.to_number⟩

end HasProfile
end FormsAsCovers.Graph.Base
