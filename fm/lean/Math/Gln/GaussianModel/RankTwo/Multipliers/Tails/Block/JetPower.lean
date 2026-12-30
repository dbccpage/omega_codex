import Gln.GaussianModel.RankTwo.Multipliers.Tails.Defs
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.ExactCut
import Gln.GaussianModel.RankTwo.Multipliers.Tails.Block.TameQuotient

namespace RankTwoForms.Tails.Block
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Varieties Maass.Cut Lin.Sub Filter Topology

variable {I : Type} {Ω : I → Lin} [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] {𝓕 : Varieties Ω (Fin 2)} {G H : ∀ n, Sys (Ω n)} {a : Fin 2}
  {ε δ ξ b M : ℝ} {w t : ℕ}

theorem isBlock (g : 𝓕.Over G) (quot : ∀ᶠ n in 𝓕.𝒰, IsQuot (H n) (G n) ∧ (G n).rank ≤ (1 + ξ) * (H n).rank) (spread : 𝓕.Spread H (δ * t ^ 2))
    (lower : 𝓕.LowerLe H b) (margin : b ^ 2 ≤ δ * t ^ 2) (deg : ∀ i, |𝓕.deg H i - (Pi.single a 1 : Fin 2 → ℝ) i * w| ≤ δ * t)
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
  refine (hasCut g quot (by positivity) ⟨d0, by linarith⟩ t' spread lower margin f v time (fun i => ?_) ?_
    (count _ _ (f.mul v) (fun i => by simpa using v.even.nonneg i) (by simpa))).mono fun T h => h.mono ((le_div_iff₀ (by positivity)).2 (by nlinarith))
  · convert deg i using 3; simp [Pi.single_apply, D0.ne']
  · calc _ = w / D * ((1 + ξ) * ((t + D) * t)) * (1 + ξ) := by fin_cases a <;> simp [mul_comm]
      _ ≤ w / D * ((1 + ξ) * ((ξ * D + D) * t)) * (1 + ξ) := by gcongr; grw [tM, l]
      _ = (1 + ξ) ^ 3 * w * t := by field_simp; ring
      _ < w * t + δ * t ^ 2 := by nlinarith
      _ = _ := by fin_cases a <;> simp [D0.ne']

variable (𝓕) in
structure Seed (a : Fin 2) (C : ℕ) (θ ρ z : ℝ) (Z G H : ∀ n, Sys (Ω n)) : Prop where
  «over» : 𝓕.Over G
  rational : 𝓕.Rational H
  even : ∃ y, 𝓕.Even Z y ∧ y a ≤ z ∧ ∀ i ≠ a, y i ≤ ρ
  deg (i) : 𝓕.deg H i ≤ C
  skew : ∀ i ≠ a, 𝓕.deg H i ≤ θ
  lower (i) : 𝓕.lower H i C ≤ 0
  tilt : (C : ℝ)⁻¹ ≤ 𝓕.tilt H a C
  size : ∀ᶠ n in 𝓕.𝒰, (H n).size ≤ C * (H n).rank
  quot : ∀ᶠ n in 𝓕.𝒰, IsQuot (H n) (G n) ∧ (G n).rank ≤ (1 + θ) * (H n).rank
  presents : Presents 𝓕 C θ Z G

set_option maxHeartbeats 400000 in
theorem exists_power {C : ℕ} (c : 2 ≤ C) (e : 0 < ε) : ∃ θ > 0, ∃ ρ > 0, ∀ z, ∃ M > 0,
    ∀ (I : Type) (Ω : I → Lin) [∀ n, Tensor (Ω n)] [∀ n, Complete (Ω n)] (𝓕 : Varieties Ω (Fin 2)) a Z G H, Seed 𝓕 a C θ ρ z Z G H →
      ∃ (m w t : ℕ) (Q : ∀ n, (Ω n).Sub Unit) (H' : _), IsBlock 𝓕 a ε M w t ((G * fun n => sys (Q n) ⊥) ^ m) (H' ^ m) ∧
        ∀ᶠ n in 𝓕.𝒰, 𝓕.const n (Q n) ∧ IsQuot (H' n) (H n * sys (Q n) ⊥) := by
  have c2 : (2 : ℝ) ≤ C := by exact_mod_cast c
  have h0 := heightsConst_pos
  obtain ⟨δ, d0, d⟩ := Degree.exists_small (41 * ·) (b := min ε 1) (by simpa)
  obtain ⟨A, long⟩ := exists_lt_nsmul e (2 * C)
  obtain ⟨B, flat⟩ := exists_lt_nsmul d0 (max 1 (A * (32 * heightsConst * C)))
  obtain ⟨ξ, x0, x⟩ := Degree.exists_small (fun ξ => max ξ (((1 + ξ) ^ 3 - 1) * (3 * C * A))) (b := δ) (by simpa)
  obtain ⟨η, e0, small⟩ := Degree.exists_small (fun η => max (2 * C * η) (max (Real.exp (2 * A * B * η) - ξ) (1 + 3 * A * η - δ))) (b := 1) (by simp [x0, d0])
  obtain ⟨N, tame⟩ := exists_tame (C := C) (by omega) e0
  obtain ⟨θ, t0, tiny⟩ := Degree.exists_small (fun θ => max (N * θ - η) (4 * θ * C ^ (A * (B * N)) - ξ)) (b := 0) (by simp [x0, e0])
  simp only [lt_min_iff, max_lt_iff, nsmul_eq_mul] at d long flat x small tiny
  have A0 : 0 < A := Nat.pos_of_ne_zero fun e => by simp only [e, Nat.cast_zero] at long; linarith
  have B0 : 0 < B := Nat.pos_of_ne_zero fun e => by simp only [e, Nat.cast_zero] at flat; linarith [flat.1]
  refine ⟨θ, t0, θ / (2 * A), by positivity, fun z => ?_⟩
  obtain ⟨M, large⟩ := exists_gt (α := ℝ) (max (max 0 (3 * C * (A * (B * N)))) (max (B * N / ξ) (A * (B * N) * z / θ)))
  simp only [max_lt_iff, div_lt_iff₀' x0, div_lt_iff₀' t0] at large
  refine ⟨M, large.1.1, fun I Ω _ _ 𝓕 a Z G H s => ?_⟩
  obtain ⟨τ, ⟨τ1, τN⟩, Q, H', norm, deg, quot⟩ := tame I Ω 𝓕 H s.rational s.size s.deg s.lower
  have oq : 𝓕.Over fun n => sys (Q n) ⊥ := quot.mono fun _ h => Sys.over_const h.1.1 h.1.2
  have τ0 : (1 : ℝ) ≤ τ := by exact_mod_cast τ1
  have θτ : θ ≤ η / τ := by rw [le_div_iff₀' (by positivity)]; grw [τN]; linarith [tiny.1]
  have θη : θ ≤ η := θτ.trans (div_le_self e0.le τ0)
  have e1 : η ≤ 1 := by nlinarith only [small.1, c2, e0]
  have lo : 1 ≤ 2 * C * 𝓕.deg H' a := by grw [← (deg a).1, ← s.tilt]; field_simp; linarith [small.1]
  have p := 𝓕.deg_nonneg H'
  obtain ⟨w, w₁, w₂, w₃⟩ : ∃ w : ℕ, A * (B * τ) * 𝓕.deg H' a ≤ w ∧ w < A * (B * τ) * 𝓕.deg H' a + 1 ∧ w ≤ 3 * C * (A * (B * τ)) :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by have := p a; positivity), Nat.ceil_le.2 (by push_cast; rw [mul_comm]; gcongr; linarith [(deg a).2, s.deg a])⟩
  rify at w₃
  have var : (A * (B * τ) : ℕ) * (2 * √(8 * heightsConst * C * τ)) ^ 2 ≤ δ * (B * τ : ℕ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]; push_cast; linear_combination (B : ℝ) * τ ^ 2 * flat.2.le
  refine ⟨A * (B * τ), w, B * τ, Q, H', isBlock ((s.over.mul oq).pow _) ?_ ((norm.upperLe.spread.pow _).mono var) (norm.lowerLe.pow _)
    (by rwa [mul_pow, Real.sq_sqrt (by positivity)]) (fun i => ?_) ⟨(C * (1 + η / τ)) ^ (A * (B * τ)), ?_⟩ (fun F y f l l' => ?_) x0 x.1.le (by linarith [d.2]) d.1.le
    (by positivity) ?_ ?_ (by grw [w₃, τN, large.1.2]) (by push_cast; grw [τN, large.2.1]), quot.mono fun _ h => ⟨h.1.1, h.2.1⟩⟩
  · filter_upwards [quot, s.quot] with n ⟨_, q, r⟩ ⟨q', r'⟩
    refine ⟨quot_pow (quot_trans q (q'.mul_right _)) _, ?_⟩
    have := (H' n).rank_nonneg
    have := (sys (Q n) ⊥).rank_nonneg
    have le : (G n * sys (Q n) ⊥).rank ≤ Real.exp (η / τ) * (Real.exp (η / τ) * (H' n).rank) := by
      have := (H n).rank_nonneg
      grw [← Real.add_one_le_exp, ← Real.add_one_le_exp, add_comm, ← r, Sys.rank_mul, Sys.rank_mul, r', θτ, mul_assoc]
    simp only [Pi.pow_apply, Pi.mul_apply, Sys.rank_pow]
    grw [le, ← mul_assoc, mul_pow, ← Real.exp_add, ← Real.exp_nat_mul, show (A * (B * τ) : ℕ) * (η / τ + η / τ) = 2 * A * B * η by push_cast; field_simp; ring]
    exacts [by gcongr; linarith [small.2.1], Sys.rank_nonneg _]
  · rw [deg_pow norm.rational]
    push_cast
    obtain rfl | n := eq_or_ne i a
    · rw [Pi.single_eq_same, abs_le]; constructor <;> nlinarith only [flat.1, τ0, w₁, w₂]
    · have := p i
      rw [Pi.single_eq_of_ne n, zero_mul, sub_zero, abs_of_nonneg (by positivity)]
      grw [(deg i).2, s.skew i n, θη]
      linear_combination (B : ℝ) * τ * small.2.2.le
  · filter_upwards [quot, s.size] with n ⟨_, q, r⟩ l
    simp only [Pi.pow_apply, Sys.rank_pow, Sys.size_pow, ← mul_pow, quot_size q]
    gcongr
    · exact (Sys.rank_nonneg _).trans (Sys.rank_le_size _)
    · grw [mul_assoc, ← r]; simpa [← mul_assoc] using mul_le_mul_of_nonneg_right l (rk_nonneg (Q n))
  · obtain ⟨v, even, va, vi⟩ := s.even
    have pr : Presents 𝓕 C θ Z (G * fun n => sys (Q n) ⊥) := fun X κ Λ o k l => le_trans (le_of_eq <| 𝓕.lim_congr <| by
      filter_upwards [o.mul s.over, quot] with n o q
      rw [← mul_assoc, Pi.mul_apply, Sys.hull_mul_const (𝓕.term n).rich o.source (Sys.over_const q.1.1 q.1.2) (mul_nonneg l (k n).le)]) (s.presents X κ Λ o k l)
    refine (pr.late c2 ⟨t0.le, θη.trans e1⟩ (s.over.mul oq) even f (m := A * (B * τ)) fun i => ?_).mono fun T h Λ l => (h Λ l).trans ?_
    · obtain rfl | n := eq_or_ne i a
      · have := even.nonneg i
        push_cast
        grw [τN, va, ← l']
        linear_combination large.2.2 + θ * Nat.cast_nonneg (α := ℝ) (B * τ)
      · grw [vi i n, ← l i]; push_cast; field_simp; norm_num
    · have := mul_nonneg (f.even.nonneg 0) (f.even.nonneg 1)
      gcongr
      grw [τN] <;> linarith [tiny.2]
  · have := p a
    push_cast
    linear_combination ε * w₁ + (B : ℝ) * τ * (lo + 𝓕.deg H' a * long.le)
  · have := sub_nonneg.2 (one_le_pow₀ (n := 3) (le_add_of_nonneg_right x0.le : 1 ≤ 1 + ξ))
    push_cast
    linear_combination ((1 + ξ) ^ 3 - 1) * w₃ + (B : ℝ) * τ * x.2

end RankTwoForms.Tails.Block
