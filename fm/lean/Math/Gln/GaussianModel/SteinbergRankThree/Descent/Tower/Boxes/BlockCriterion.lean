import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.JetPower

namespace SteinbergRankThree.Descent.Tower.Boxes
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Cut Filter Topology
variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {G H F V : ∀ n, Sys (Ω n)}
  {j : I → ℕ} {y : Fin 2 → ℝ} {a : Fin 2} {ε δ γ ξ P M : ℝ}
open RankTwoForms.Tails
open RankTwoForms.Tails.Block hiding hasCut isBlock

theorem hasCut {t : ℝ} (g : 𝓕.Over G) (quot : ∀ᶠ n in 𝓕.𝒰, IsQuot (H n) (G n) ∧ (G n).rank ≤ γ * (H n).rank) (g0 : 0 < γ) (d : δ ∈ Set.Ioc 0 1) (t0 : 0 < t)
    (spread : 𝓕.Spread H (δ * t ^ 2)) (many : t ^ 2 + t * (𝓕.deg H 0 + 𝓕.deg H 1) ≤ 𝓕.dim (F * H) + δ * t ^ 2 / 2)
    (f : 𝓕.Box F fun _ => t) (v : 𝓕.Box V y) {τ}
    (time : 𝓕.Timed V j τ) (deg : ∀ i, |𝓕.deg H i - τ * y i| ≤ δ * t) (cost : τ * P * γ < τ * (y 0 + y 1) * t + δ * t ^ 2)
    (count : ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (T.sys * (F * V) * G) T.κ Λ ≤ P) :
    ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, 𝓕.HasCut V j ((1 - 40 * δ) / γ) (T.sys * F * G) := by
  have d0 := d.1
  have h := spread.rational.over
  filter_upwards [count, eventually_width_le_of_mem _ (mul_pos d0 t0)] with T count thin
  have o := T.over.mul f.even.over
  obtain ⟨σ, C, cut, few⟩ := time.exists_cut_of_le (o.mul g) T.κ_pos (D := P) (by rwa [mul_right_comm _ G, mul_assoc T.sys])
  have q : ∀ᶠ n in 𝓕.𝒰, IsQuot ((T.sys * F * H) n) ((T.sys * F * G) n) ∧ ((T.sys * F * G) n).rank ≤ γ * ((T.sys * F * H) n).rank := quot.mono fun n q =>
    ⟨quot_mul q.1 _, by rw [Pi.mul_apply _ G, Pi.mul_apply _ H, Sys.rank_mul, Sys.rank_mul]; nlinarith [((T.sys * F) n).rank_nonneg, q.2]⟩
  obtain ⟨η, p, e, c⟩ := exists_slow_pos fun η e => (cut.cut η e).and (cut.over.and q)
  obtain ⟨σ', C', cut', same⟩ := (o.mul h).exists_isCut (η := (η · * γ))
    (c.mono fun n ⟨c, x, q, l⟩ => cut_quot c x.source q (by nlinarith [p n])) (by simpa using e.mul_const γ)
  refine ⟨σ, C, (div_le_iff₀ g0).2 (le_trans ?_ (le_of_tendsto_of_tendsto cut'.share (cut.share.mul_const γ) ?_)), cut⟩
  swap
  · filter_upwards [same, q, o.mul h, o.mul g] with n s q h g
    rw [div_mul_eq_mul_div, div_le_div_iff₀ h.pos g.pos, mul_assoc (C n).rank]
    exact mul_le_mul s.2 q.2 g.pos.le (Sys.rank_nonneg _)
  have up : 𝓕.dim (F * H) ≤ t ^ 2 * (1 / 2 + 13 * δ + σ' / 2) + (τ * (y 0 + y 1) * t + δ * t ^ 2) := ciSup_le fun Λ => by
    refine (T.isPad.hull_le_sub (K := C') (f.even.over.mul h) Λ.cast_nonneg ?_ (by simpa only [Pi.mul_apply, mul_assoc] using cut'.share)).trans (add_le_add ?_ le_rfl)
    · filter_upwards [cut'.isSub, same, q, few _ ((lt_div_iff₀ g0).2 cost)] with n sub s q few
      rw [show T.sys n * (F * H) n = (T.sys * F * H) n from (mul_assoc ..).symm, s.1, quot_size q.1]
      have c0 : 0 ≤ τ * (y 0 + y 1) * t + δ * t ^ 2 := by have := time.nonneg; have := v.even.nonneg 0; have := v.even.nonneg 1; positivity
      have := T.κ_pos n
      exact ⟨sub, by grw [few, q.2]; field_simp; rfl⟩
    have x := (T.even.mul f.even).spread.mul spread
    refine (cut'.hull_le_spread time x v.even.lowerLe t Λ.cast_nonneg).trans ?_
    have small (i) : |𝓕.deg (T.sys * F * H) i - τ * 𝓕.deg V i - t| ≤ 2 * (δ * t) := by
      rw [deg_mul (T.even.mul f.even).rational spread.rational, (T.even.mul f.even).deg_eq, v.even.deg_eq, Pi.add_apply, abs_le]
      constructor <;> linarith [abs_le.1 (deg i), thin i (by simp), T.width_pos i]
    beta_reduce
    have s₀ := small 0
    have s₁ := small 1
    generalize 𝓕.deg (T.sys * F * H) 0 - τ * 𝓕.deg V 0 - t = e₀, 𝓕.deg (T.sys * F * H) 1 - τ * 𝓕.deg V 1 - t = e₁ at s₀ s₁ ⊢
    have sum : t ^ 2 / 2 + t * (e₀ + e₁) + e₀ ^ 2 + e₁ ^ 2 + δ * t ^ 2 ≤ t ^ 2 * (1 / 2 + 13 * δ) := by
      rw [abs_le] at s₀ s₁
      linear_combination t * (s₀.2 + s₁.2) + sq_le_sq' s₀.1 s₀.2 + sq_le_sq' s₁.1 s₁.2 + 8 * δ * t ^ 2 * d.2
    linear_combination Real.exp (-τ) * sum + t ^ 2 * (1 / 2 + 13 * δ) * Real.exp_le_one_iff.2 (neg_nonpos.2 time.nonneg)
  refine le_of_mul_le_mul_left ?_ (pow_pos t0 2)
  linear_combination 2 * (many + up + t * ((abs_le.1 (deg 0)).1 + (abs_le.1 (deg 1)).1)) + 7 * t ^ 2 * d0.le

theorem isBlock {w t : ℕ} (g : 𝓕.Over G) (quot : ∀ᶠ n in 𝓕.𝒰, IsQuot (H n) (G n) ∧ (G n).rank ≤ (1 + ξ) * (H n).rank) (spread : 𝓕.Spread H (δ * t ^ 2))
    (many : ∀ F, 𝓕.Box F (fun _ => t) → t ^ 2 + t * (𝓕.deg H 0 + 𝓕.deg H 1) ≤ 𝓕.dim (F * H) + δ * t ^ 2 / 2)
    (deg : ∀ i, |𝓕.deg H i - (Pi.single a 1 : Fin 2 → ℝ) i * w| ≤ δ * t)
    (size : ∃ C : ℝ, ∀ᶠ n in 𝓕.𝒰, (H n).size ≤ C * (H n).rank)
    (count : ∀ F y, 𝓕.Box F y → (∀ i, t ≤ y i) → t + M ≤ y a → ∀ᶠ T : 𝓕.Pad in 𝓕.late .univ, ∀ Λ, 0 ≤ Λ → 𝓕.hullIn (T.sys * F * G) T.κ Λ ≤ (1 + ξ) * (y 0 * y 1))
    (x0 : 0 < ξ) (x1 : ξ ≤ δ) (d1 : δ ≤ 1 / 2) (de : 41 * δ ≤ ε) (t0 : 0 < t) (thin : t ≤ ε * w) (wide : ((1 + ξ) ^ 3 - 1) * w < δ * t) (wM : w ≤ M)
    (tM : t ≤ ξ * M) : IsBlock 𝓕 a ε M w t G H := by
  have t' : (0 : ℝ) < t := by positivity
  have d0 := x0.trans_le x1
  have M0 : 0 < M := pos_of_mul_pos_right (t'.trans_le tM) x0.le
  refine { pos := Nat.pos_of_ne_zero fun e => by simp [e, t0.ne'] at thin, width := wM, thin, «over» := g, rational := spread.rational, size, upper := fun i m => ?_,
           rank := quot.mono fun n h => by grw [h.2, x1, ← de]; exacts [by nlinarith [(H n).rank_nonneg], Sys.rank_nonneg _, Sys.rank_nonneg _], cut := ?_ }
  · obtain rfl | m0 := m.eq_zero_or_pos
    · simp [Even.one.upper_eq]
    have s := spread.pow m
    have cheb := upper_le s i (t := m * t / 2) (by positivity)
    refine (s.rational.upper_anti i (u := 𝓕.deg (H ^ m) i + m * t / 2) (add_nonneg (deg_nonneg ..) (by positivity)) ?_).trans ?_
    · rw [deg_pow spread.rational]; linear_combination (m : ℝ) * ((abs_le.1 (deg i)).2 + thin + (t : ℝ) * d1)
    calc _ ≤ δ * t := le_of_mul_le_mul_left (by linarith) (show (0 : ℝ) < m * t by positivity)
      _ ≤ M := by nlinarith
      _ ≤ _ := le_mul_of_one_le_right M0.le (Real.one_le_sqrt.2 (by exact_mod_cast m0))
  intro D V j F l v time f
  have D0 := M0.trans_le l
  refine (hasCut g quot (by positivity) ⟨d0, by linarith⟩ t' spread (many F f) f v time (fun i => ?_) ?_
    (count _ _ (f.mul v) (fun i => by simpa using v.even.nonneg i) (by simpa))).mono fun T h => h.mono ((le_div_iff₀ (by positivity)).2 (by nlinarith))
  · convert deg i using 3; simp [Pi.single_apply, D0.ne']
  · calc _ = w / D * ((1 + ξ) * ((t + D) * t)) * (1 + ξ) := by fin_cases a <;> simp [mul_comm]
      _ ≤ w / D * ((1 + ξ) * ((ξ * D + D) * t)) * (1 + ξ) := by gcongr; grw [tM, l]
      _ = (1 + ξ) ^ 3 * w * t := by field_simp; ring
      _ < w * t + δ * t ^ 2 := by nlinarith
      _ = _ := by fin_cases a <;> simp [D0.ne']

end SteinbergRankThree.Descent.Tower.Boxes
