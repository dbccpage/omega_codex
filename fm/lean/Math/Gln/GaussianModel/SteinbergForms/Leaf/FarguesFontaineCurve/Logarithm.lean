import Gln.GaussianModel.SteinbergForms.Leaf.FarguesFontaineCurve.GaussSlopes

noncomputable section
namespace SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Filter
open scoped NNReal Topology
variable [SteinbergRankThree.Datum] {K : Type} [NontriviallyNormedField K] [NormedAlgebra ℚ_[ℓ] K] [InC K] {ρ u γ : ℝ} {κ : ℝ≥0}
namespace Curve
variable {x y : Roots ℂ_[ℓ]} {w : Valuation Curve ℝ≥0} {f g : Curve}

theorem pow_pow_sub_le (a : w f ≤ κ) (b : w g ≤ κ) (k : κ ≤ 1) (h : w (f - g) ≤ w ℓ * κ) (n : ℕ) : w (f ^ ℓ ^ n - g ^ ℓ ^ n) ≤ (w ℓ * κ) ^ n * w (f - g) := by
  induction n with
  | zero => simp
  | succ n i =>
    have o : w ℓ * κ ≤ 1 := mul_le_one' (val_nat ..) k
    have l := i.trans (mul_le_of_le_one_of_le (pow_le_one' o n) h)
    have m {f : Curve} (a : w f ≤ κ) : w (f ^ ℓ ^ n) ≤ κ := by grw [map_pow, a]; exact pow_le_of_le_one (by simp) k (pow_ne_zero _ prime.ne_zero)
    grw [pow_succ ℓ, pow_mul, pow_mul, pow_succ', mul_assoc, ← i, val_pow_sub w (m a) (m b)]
    refine max_le ?_ ((pow_le_pow_of_le_one (by simp) (l.trans o) prime.two_le).trans (by rw [sq]; exact mul_le_mul' l le_rfl))
    grw [pow_le_of_le_one (by simp) k (Nat.sub_ne_zero_of_lt prime.one_lt), mul_assoc]

def tilt (x : Roots ℂ_[ℓ]) : Tilted := ⟨fun k => x ((ℓ : ℚ_[ℓ])⁻¹ ^ k), fun k => by rw [← Roots.apply_nat_mul, pow_succ', mul_inv_cancel_left₀ ell_ne]⟩
@[simp] theorem tilt_zero : tilt 0 = 1 := rfl
theorem tilt_add (x y) : tilt (x + y) = tilt x * tilt y := rfl
theorem tilt_nsmul (n : ℕ) (x) : tilt ((n : ℚ_[ℓ]) • x) = tilt x ^ n := by ext k; rw [Tilted.seq_pow]; exact x.apply_nat_mul ..
@[simp] theorem untilt_tilt (x) : untilt (tilt x) = x 1 := by simp [untilt_apply, tilt]
@[simp] theorem nnnorm_tilt (x) : ‖tilt x‖₊ = 1 := by rw [← nnnorm_untilt, untilt_tilt]; ext; simp
@[simp] theorem nnnorm_tilt_sub (x) : ‖tilt x - 1‖₊ = ‖x‖₊ := by
  have k (c : ℝ≥0) (e : 0 < c) : ‖tilt x - 1‖₊ ≤ c ↔ ‖x‖₊ ≤ c := by
    obtain ⟨n, h, l⟩ := (x.eventually_norm.and ((tendsto_pow_atTop_atTop_of_one_lt prime.one_lt).eventually (eventually_geometric (powNeg_lt_one_iff.2 one_pos) 1 e))).exists
    have o := pow_ne_zero n prime.ne_zero
    obtain ⟨c, rfl⟩ : ∃ d, d ^ ℓ ^ n = c := ⟨_, NNReal.rpow_inv_natCast_pow c o⟩
    rw [← Tilted.seq_sub_le_iff n (by simp) (by simp) (le_of_pow_le_pow_left₀ o (by simp) (by simpa using l)), ← pow_le_pow_iff_left₀ (by simp) (by simp) o]
    exact iff_of_eq congr($h ≤ _)
  exact le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c h => (k c h.pos).2 h.le) (le_of_forall_gt_imp_ge_of_dense fun c h => (k c h.pos).1 h.le)
theorem exists_tilt {a : Tilted} (h : ‖a‖₊ < 1) : ∃ x, tilt x - 1 = a := by
  obtain ⟨x, e⟩ := Roots.exists_of_seq (c := (a + 1).seq) (fun k => show ‖_‖₊ < 1 by
    refine lt_of_le_of_lt ((Tilted.seq_sub_le_iff k (NormedField.valuation.map_add_le h.le nnnorm_one.le) nnnorm_one.le (le_max_left _ ‖a.seq k‖₊)).2 ?_) ?_
    · simp [← Tilted.seq_le_iff]
    · exact max_lt (by simp) ((pow_lt_one_iff (pow_ne_zero k prime.ne_zero)).1 (by rwa [a.nnnorm_seq]))) (a + 1).seq_succ
  exact ⟨x, sub_eq_of_eq_add (Tilted.ext (funext e))⟩
theorem exists_depth (p : 0 < κ) (l : κ < 1) : ∃ u > 0, κ = pw (ℓ * u) := by
  obtain ⟨v, rfl⟩ := exists_eq_negPower p
  obtain ⟨u, rfl⟩ := exists_ell_mul v
  exact ⟨u, by simpa [prime.pos] using l, rfl⟩
theorem exists_depth_le (l : κ < 1) : ∃ u > 0, κ ≤ pw (ℓ * u) :=
  have ⟨_, a, b⟩ := exists_between l
  have ⟨u, p, e⟩ := exists_depth a.pos b
  ⟨u, p, e ▸ a.le⟩
theorem exists_size (h : x ≠ 0) : ∃ u > 0, ‖x‖₊ = pw (ℓ * u) ∧ x.size = (ℓ - 1) * u := by
  have : (0 : ℝ) < ℓ - 1 := by linarith [two_le]
  exact ⟨_, div_pos (Roots.size_pos h) this, by rw [Roots.nnnorm_eq h]; ring_nf, by field_simp⟩

def ex (x : Roots ℂ_[ℓ]) : Curve := teich (tilt x)
theorem ex_add (x y) : ex (x + y) = ex x * ex y := map_mul teich (tilt x) (tilt y)
theorem ex_nsmul (n : ℕ) (x) : ex ((n : ℚ_[ℓ]) • x) = ex x ^ n := by simp [ex, tilt_nsmul]
theorem Under.ex (h : Under ρ w) (x) : w (ex x) = 1 := (h.teich _).trans (nnnorm_tilt x)
theorem ex_sub_one (p : 0 < ρ) (x) : gauss ρ (ex x - 1) ≤ max (pw ρ) ‖x‖₊ :=
  val_le _ (teich (tilt x - 1)) (le_max_of_le_left (by
    simpa [ex, sub_sub] using carry_one p (a := 1) (by simp) ((nnnorm_tilt_sub x).trans_le x.norm_lt_one.le))) (by simp)
theorem ex_sub_teich (p : 0 < ρ) (k : ‖x‖₊ ≤ pw (ℓ * u)) (o : 0 ≤ u) (l : (ℓ - 1) * u ≤ ρ) : gauss ρ (ex x - 1 - teich (tilt x - 1)) ≤ pw (ρ + u) := by
  simpa [ex] using carry_le p (a := 1) (by simp) ((nnnorm_tilt_sub x).trans_le k) o l
theorem ex_sub_le (p : 0 < ρ) (k : ‖x‖₊ ≤ pw (ℓ * u)) (o : 0 ≤ u) (l : (ℓ - 1) * u ≤ ρ) : gauss ρ (ex x - 1) ≤ pw (ℓ * u) := by
  simpa [ex] using teich_sub_le p (a := 1) (by simp) ((nnnorm_tilt_sub x).trans_le k) o l
theorem tendsto_ex (x) : Tendsto (fun n : ℕ => ex x ^ ℓ ^ n - 1) atTop (𝓝 0) := tendsto_zero.2 fun ρ p =>
  have : max (pw ρ) ‖x‖₊ < 1 := max_lt (by simpa) x.norm_lt_one
  squeeze (geometric this (max (pw ρ) ‖x‖₊)) (by
    simpa using val_pow_pow_sub (gauss ρ) ((under p).ex x).le (y := 1) (by simp) (by simp [gauss_ell p]) this.le (by simpa using ex_sub_one p x))

def slope (f : Curve) (n : ℕ) : Curve := (ℓ : ℚ_[ℓ]) ^ (-n : ℤ) • (f ^ ℓ ^ n - 1)
theorem slope_add (f n m) : slope f (n + m) = (ℓ : ℚ_[ℓ]) ^ (-m : ℤ) • slope (f ^ ℓ ^ m) n := by
  rw [slope, slope, smul_smul, ← zpow_add₀ ell_ne, ← pow_mul, ← pow_add, add_comm]; push_cast; rw [neg_add]
theorem Under.slope (h : Under ρ w) (k : κ ≤ 1) (l : w (f - 1) ≤ pw ρ * κ) (n) : w (slope f (n + 1) - slope f n) ≤ pw ρ ^ n * (κ * w (f - 1)) := by
  have b : w f ≤ 1 := val_le w 1 (l.trans (mul_le_one' (negPower_le_one.2 h.pos.le) k)) (by simp)
  have s := pow_pow_sub_le b (g := 1) (by simp) le_rfl (by grw [h.ell, l, k]) n
  rw [one_pow, mul_one, h.ell] at s
  have e (g : Curve) : Curve.slope g 1 - Curve.slope g 0 = (ℓ : ℚ_[ℓ]) ^ (-1 : ℤ) • ((∑ i ∈ .range ℓ, (g ^ i - 1 ^ i)) * (g - 1)) := by
    rw [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, smul_sub]
    simp [Curve.slope, ← smul_mul_assoc, ← Nat.smul_one_eq_cast (R := Curve), ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], ell_ne, -nsmul_eq_mul, -Algebra.smul_mul_assoc]
  have t := w.map_sum_le (s := .range ℓ) fun i _ => (val_pow_sub_pow w (w.integer.pow_mem b (ℓ ^ n)) (y := 1) (by simp) i).trans s
  grw [l] at t
  grw [add_comm, slope_add, show Curve.slope f n = _ from zero_add n ▸ slope_add f 0 n, ← smul_sub, e, h.zpow, h.zpow, map_mul, t, s]
  simp only [Int.cast_neg, neg_mul, negPower_neg, Int.cast_one, one_mul, Int.cast_natCast, mul_comm (n : ℝ), ← negPower_pow]
  have := negPower_pos ρ
  apply le_of_eq; field_simp

def lg (x : Roots ℂ_[ℓ]) : Curve := limUnder atTop (slope (ex x))
theorem tendsto_slope_log (x) : Tendsto (slope (ex x)) atTop (𝓝 (lg x)) := by
  obtain ⟨f, s⟩ : Summable fun n => slope (ex x) (n + 1) - slope (ex x) n := summable fun ρ p => by
    obtain ⟨m, l⟩ := ((tendsto_zero.1 (tendsto_ex x) ρ p).eventually_le_const (u := pw ρ * 1) (by simp)).exists
    rw [Nat.cofinite_eq_atTop, ← tendsto_add_atTop_iff_nat m]
    simp only [add_right_comm _ m 1, slope_add _ _ m, ← smul_sub, (under p).zpow]
    simpa using (squeeze (geometric (powNeg_lt_one_iff.2 p) _) ((under p).slope le_rfl l)).const_mul (pw ((-m : ℤ) * ρ))
  exact tendsto_nhds_limUnder ⟨f + slope (ex x) 0, by simpa only [Finset.sum_range_sub, sub_add_cancel] using s.tendsto_sum_nat.add_const (slope (ex x) 0)⟩
theorem Under.lg (h : Under ρ w) (k : κ ≤ 1) (l : w (Curve.ex x - 1) ≤ pw ρ * κ) : w (lg x - (Curve.ex x - 1)) ≤ κ * w (Curve.ex x - 1) :=
  h.le_of_tendsto ((tendsto_slope_log x).sub_const _) <| .of_forall fun n => by
    induction n with
    | zero => simp [Curve.slope]
    | succ n i => exact val_trans w _ ((h.slope k l n).trans (mul_le_of_le_one_left' (pow_le_one' (negPower_le_one.2 h.pos.le) n))) i
theorem gauss_log_sub_teichmuller_le (k : ‖x‖₊ ≤ pw (ℓ * u)) (o : 0 < γ) (a : (ℓ - 1) * u + γ ≤ ρ) (b : ρ + γ ≤ ℓ * u) : gauss ρ (lg x - teich (tilt x - 1)) ≤ pw (ℓ * u + γ) := by
  have q : 0 ≤ u := by linarith
  have p : 0 < ρ := by nlinarith [two_le]
  have l := ex_sub_le p k q (by linarith)
  refine val_trans _ (ex x - 1) ?_ ((ex_sub_teich p k q (by linarith)).trans (negPower_anti (by linarith)))
  grw [(under p).lg (negPower_le_one.2 o.le) (l.trans (by simpa [← pw_add])), l, ← pw_add, add_comm]
theorem gauss_log_le (k : ‖x‖₊ ≤ pw (ℓ * u)) (o : 0 < u) : gauss (ℓ * u - u / 2) (lg x) ≤ pw (ℓ * u) :=
  val_le _ _ ((gauss_log_sub_teichmuller_le k (half_pos o) (by linarith) (by linarith)).trans (negPower_anti (by linarith))) (by simpa)
theorem log_add₂ (x y) : lg (x + y) = lg x + lg y := by
  have := (tendsto_slope_log x).add ((tendsto_sub_nhds_zero_iff.1 (tendsto_ex x)).mul (tendsto_slope_log y))
  rw [one_mul] at this
  exact tendsto_nhds_unique (tendsto_slope_log _) (this.congr fun n => by simp only [slope, ex_add, Algebra.smul_def]; ring)
theorem nnnorm_smul_le {c : ℚ_[ℓ]} (h : ‖c‖₊ ≤ 1) (x : Roots ℂ_[ℓ]) : ‖c • x‖₊ ≤ ‖x‖₊ := by
  rcases eq_or_ne c 0 with rfl | o
  · simp
  exact (Roots.norm_smul o x).trans_le (Real.rpow_le_self_of_le_one (by simp) x.norm_lt_one.le ((one_le_inv₀ (by simpa)).2 h))
theorem log_smul₃ (c : ℚ_[ℓ]) (x) : lg (c • x) = c • lg x := by
  let g : ℚ_[ℓ] →+ Curve := .mk' (fun c => lg (c • x) - c • lg x) fun _ _ => by simp only [add_smul, log_add₂]; abel
  obtain ⟨u, o, l⟩ := exists_depth_le (κ := ‖x‖₊) x.norm_lt_one
  have p : 0 < ℓ * u - u / 2 := by nlinarith [two_le]
  have m (n : ℕ) (c) : g (ℓ ^ n * c) = ℓ ^ n * g c := by simpa using map_nsmul g (ℓ ^ n) c
  obtain ⟨k, h⟩ := (eventually_int c).exists
  suffices g (ℓ ^ k * c) = 0 from sub_eq_zero.1 (show g c = 0 by simpa [m, prime.ne_zero] using this)
  refine (gauss_eq_zero p).1 (le_zero_iff.1 (ge_of_tendsto' (geometric (powNeg_lt_one_iff.2 p) (pw (ℓ * u))) fun n => ?_))
  obtain ⟨z, d, b, e⟩ := exists_nat h n
  rw [e, map_add, ← Nat.smul_one_eq_cast z, map_nsmul, show g 1 = 0 by simp [g], smul_zero, zero_add, m, map_mul, map_pow, gauss_ell p]
  refine mul_le_mul' le_rfl (Valuation.map_sub_le _ (gauss_log_le ((nnnorm_smul_le b x).trans l) o) ?_)
  rw [(under p).smul]; exact mul_le_of_le_one_of_le (NNReal.rpow_le_one b p.le) (gauss_log_le l o)
end Curve

namespace Roots
open SteinbergForms.Leaf.Curve

def fn : Roots K →ₗ[ℚ_[ℓ]] Curve := (⟨⟨Curve.lg, log_add₂⟩, Curve.log_smul₃⟩ : Roots ℂ_[ℓ] →ₗ[ℚ_[ℓ]] Curve) ∘ₗ up
@[simp] theorem fn_up (x : Roots K) : fn (up x) = fn x := (rfl)
theorem _root_.SteinbergForms.Leaf.Curve.fn_eq (x : Roots ℂ_[ℓ]) : fn x = Curve.lg x := (rfl)
attribute [irreducible] fn

@[simp] theorem frob_fn (x : Roots K) : (fn x).frob = ℓ * fn x := by
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ_[ℓ], ← fn_up, ← map_smul, fn_eq, fn_eq]
  exact tendsto_nhds_unique ((continuous_frob.tendsto _).comp (tendsto_slope_log _)) ((tendsto_slope_log _).congr fun n => by rw [ex_nsmul]; simp [Curve.slope, ex])
@[simp] theorem theta_fn (x : Roots K) : (fn x).theta = toC (log x) := by
  rw [← fn_up, fn_eq, ← log_up]
  refine tendsto_nhds_unique ((continuous_theta.tendsto _).comp (tendsto_slope_log _)) ((tendsto_log _).congr fun n => ?_)
  have := x.apply_nat_mul (ℓ ^ n) 1
  simp only [Nat.cast_pow, mul_one] at this
  simp [Curve.slope, ex, this, Algebra.smul_def, div_eq_inv_mul]

end Roots
end SteinbergForms.Leaf
