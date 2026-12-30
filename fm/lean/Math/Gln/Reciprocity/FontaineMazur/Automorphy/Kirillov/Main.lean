import Gln.Reciprocity.FontaineMazur.Automorphy.CuspForms.NearIdentity
import Gln.Reciprocity.FontaineMazur.Automorphy.Kirillov.Global
import Gln.Reciprocity.FontaineMazur.Automorphy.ReductionTheory.LatticeSlopes

open Filter Real

namespace FontaineMazurTheory.Automorphy

variable {K : Type} [Field K] [NumberField K] {n j : ℕ} {a : Place K → Fin n → ℂ} {θ : ℝ}

variable (K j) in
private theorem exists_translate (hθ : 0 < θ) : ∃ c : ℕ, ∀ M ≥ j + 2, ∀ r ∈ ball K j M, ∀ y, c * log M ≤ degree y →
    SlopesLE (θ / 2 * degree y) y → |degree r| ≤ degree y / 4 ∧ SlopesLE (θ * degree (y * r)) (y * r) := by
  obtain ⟨d, deg⟩ := exists_abs_degree_ball_le K j
  obtain ⟨s, slope⟩ : ∃ s : ℝ, ∀ M ≥ j, ∀ r ∈ ball K j M, ∀ y μ, SlopesLE μ y → SlopesLE (μ + s * log M) (y * r) :=
    ⟨_, fun M hM r hr y μ h => h.mul_ball hr hM⟩
  obtain ⟨c, hc⟩ := exists_nat_ge (max (4 * d : ℝ) (4 * s / θ))
  rw [max_le_iff, div_le_iff₀ hθ] at hc
  refine ⟨c, fun M hM r hr y big h => ?_⟩
  have L := log_natCast_nonneg M
  have le : |degree r| ≤ degree y / 4 := by nlinarith [deg M (by omega) r hr, hc.1]
  refine ⟨le, (slope M (by omega) r hr y _ h).mono ?_⟩
  rw [degree_mul]; nlinarith [(abs_le.1 le).1, hc.2]

theorem SmallNearSeries.smallPairing (h : SmallNearSeries a j θ) (ha : IsUnitary a) (hj : 0 < j) (hθ : 0 < θ) :
    SmallPairing a j (θ / 2) := by
  obtain ⟨c₁, h⟩ := h
  obtain ⟨k, k0, main⟩ := Kirillov.exists_norm_pairing_le ha hj
  obtain ⟨c₂, move⟩ := exists_translate K j hθ
  refine ⟨(c₂ + 2 * c₁) * (2 * k) + 2, fun B c => ?_⟩
  obtain ⟨C, main⟩ := main c
  obtain ⟨m, hm⟩ : ∃ m, m = 2 * C + B + 1 := ⟨_, rfl⟩
  obtain ⟨N₀, two, -, h⟩ := h m m (4 * c)
  obtain ⟨e₀, h⟩ := eventually_atTop.1 h
  refine ⟨m, ?_⟩
  filter_upwards [eventually_multiples (main m (by omega)), eventually_dvd (N₀ := N₀) (by omega),
    eventually_ge_nat (N₀ ^ (e₀ + 1)), eventually_ge_nat (j + 2)] with N main dvd big hN Θ hΘ osc supp
  have pos : 0 < N := by omega
  obtain ⟨e, he, lo, hi⟩ : ∃ e ≥ e₀ + 1, N₀ ^ e ≤ N ∧ N < N₀ ^ (e + 1) :=
    ⟨_, Nat.le_log_of_pow_le two big, Nat.pow_log_le_self _ pos.ne', Nat.lt_pow_succ_log_self two N⟩
  obtain ⟨w, hw, small⟩ := h e (by omega)
  obtain ⟨M, M0, d₁, d₂, d₃, sq⟩ : ∃ M > 0, N ∣ M ∧ N₀ ^ e ∣ M ∧ M ∣ N ^ (e + 1) ∧ M ≤ N ^ 2 :=
    ⟨N₀ ^ e * N, by positivity, dvd_mul_left .., dvd_mul_right .., mul_dvd_mul_right (pow_dvd_pow_of_dvd dvd e) N, by nlinarith⟩
  have NM := Nat.le_of_dvd M0 d₁
  have same : off N a = off M a := funext fun v => by
    rw [off, off, propext (a := Divides v N)
      ⟨(Hecke.divides_of_dvd · d₁), fun h => Hecke.divides_of_pow (Hecke.divides_of_dvd h d₃)⟩]
  have logs {p q : ℕ} (h0 : 0 < p) (le : p ≤ q) : log p ≤ log q := log_le_log (mod_cast h0) (mod_cast le)
  have l₁ : e * log N₀ ≤ log N := by simpa using logs (by positivity) lo
  have l₂ : log N ≤ 2 * e * log N₀ := by
    simpa using logs pos (hi.le.trans (Nat.pow_le_pow_right (by omega) (by omega : e + 1 ≤ 2 * e)))
  have l₃ : log (M ^ k : ℕ) ≤ k * (2 * log N) := by simpa using logs (by positivity) (Nat.pow_le_pow_left sq k)
  rw [same]
  refine (main M M0 d₁ N₀ w Θ (1 / N ^ m) (dvd.trans d₁)
    ⟨hw.whittaker, hw.osc.of_dvd d₂ M0, fun g hg => (hw.support g hg).imp fun _ => (ball_mono d₂ M0 ·),
      hw.large.trans (by gcongr; exact lo.trans NM)⟩ (Hecke.isSpherical_of_oscillation hw.osc (by omega)).of_pow hΘ (osc.of_dvd d₁ M0)
    (fun y hy => ⟨le_trans (by positivity) (supp y hy).1, (supp y hy).2.1.trans (by gcongr)⟩) (by positivity)
    fun r hr u hu y hy => ?_).trans ?_
  · obtain ⟨low, high, stable⟩ := supp y hy
    replace low : c₂ * log (M ^ k : ℕ) + 2 * (c₁ * log (M ^ k : ℕ)) + 2 * log N ≤ degree y := by
      grw [l₃, ← low]; push_cast; linarith
    have p₁ : 0 ≤ c₁ * log (M ^ k : ℕ) := by positivity
    have p₂ : 0 ≤ c₂ * log (M ^ k : ℕ) := by positivity
    have p₃ := log_natCast_nonneg N
    obtain ⟨le, stable⟩ := move _ ((hN.trans NM).trans (Nat.le_self_pow k0.ne' M)) r hr y (by linarith) stable
    obtain ⟨r₁, r₂⟩ := abs_le.1 le
    have deg := degree_mul y r
    refine (small u _ (M ^ k) (by positivity) (fun i => (hu i).arch) (fun i v => by simpa using (hu i).finite v)
      (by linarith) (by linarith) (by grw [l₂] at high; push_cast; linarith) stable).trans ?_
    rw [neg_mul, exp_neg, exp_nat_mul, one_div]
    gcongr
    exact (log_le_iff_le_exp (by positivity)).1 (by linarith)
  · have two : (2 : ℝ) ≤ N := mod_cast (by omega : 2 ≤ N)
    calc _ ≤ ((N : ℝ) ^ 2) ^ C * (1 / N ^ m + 1 / N ^ m) := by gcongr; exact mod_cast sq
      _ = 2 / N * ((N : ℝ) ^ B)⁻¹ := by rw [hm]; field_simp; ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ two (by positivity))

theorem SmallSeries.smallPairing (h : SmallSeries a j θ) (ha : IsUnitary a) (hj : 0 < j) (hθ : 0 < θ) :
    SmallPairing a j (θ / 2) :=
  h.near.smallPairing ha hj hθ

end FontaineMazurTheory.Automorphy
