import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Landau
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.ZeroRepulsion.LogDerivativeSeries

noncomputable section
namespace AutomorphicGLn.Converse.Zeros
open AutomorphicGLn.Statement Filter Topology Real Metric
open Complex (I)

variable {k : Type} [Field k] [NumberField k] {F : Forms k} (P : F.ImaginaryQuadraticCuspFormHypotheses) {σ τ : F.Form}

open Classical in
def pole (σ τ : F.Form) : ℕ := if σ = τ then 1 else 0

@[simp] theorem pole_self (σ : F.Form) : pole σ σ = 1 := by simp [pole]

theorem pole_of_ne (h : σ ≠ τ) : pole σ τ = 0 := by simp [pole, h]

theorem exists_entire (nσ : F.IsNormalised σ) (nτ : F.IsNormalised τ) : ∃ E : ℂ → ℂ, (∀ s, AnalyticAt ℂ E s) ∧
    (∀ s, 1 ≤ s.re → E s ≠ 0) ∧ ∀ s, σ ≠ τ ∨ s ≠ 1 → E =ᶠ[𝓝 s] fun s => (s - 1) ^ pole σ τ * P.L σ τ s := by
  obtain ⟨β, h⟩ := P.rankinSelberg σ τ nσ nτ
  obtain ne | rfl := ne_or_eq σ τ
  · exact ⟨P.L σ τ, fun s => h.analytic s (.inl ne), fun s hs => ne_zero_of_one_le P nσ nτ hs (.inl ne), by simp [pole_of_ne ne]⟩
  obtain ⟨g, hg, g1, e⟩ := (meromorphicOrderAt_eq_int_iff
    (meromorphicAt_of_meromorphicOrderAt_ne_zero (by rw [h.pole rfl]; decide))).1 (h.pole rfl)
  have away (s : ℂ) (n : s ≠ 1) : Function.update (fun s => (s - 1) * P.L σ σ s) 1 (g 1) =ᶠ[𝓝 s] fun s => (s - 1) * P.L σ σ s :=
    (eventually_ne_nhds n).mono fun z hz => by simp [hz]
  refine ⟨Function.update (fun s => (s - 1) * P.L σ σ s) 1 (g 1), fun s => ?_, fun s hs => ?_, by simpa using away⟩ <;>
    obtain rfl | n := eq_or_ne s 1
  · refine hg.congr ((eventually_nhdsWithin_iff.1 e).mono fun z hz => ?_)
    obtain rfl | n := eq_or_ne z 1
    · simp
    · simp [n, hz n, sub_ne_zero.2 n]
  · exact ((analyticAt_id.sub analyticAt_const).mul (h.analytic s (.inr n))).congr (away s n).symm
  · simpa
  · simp [n, sub_ne_zero.2 n, ne_zero_of_one_le P nσ nσ hs (.inr n)]

theorem exists_upper (K : ℕ) : ∃ c : ℕ, ∀ᶠ Y in atTop, ∀ σ ∈ F.small K Y, ∀ τ ∈ F.small K Y, ∀ s : ℂ, 0 ≤ s.re → 1 + ‖s‖ ≤ Y ^ 2 →
    ‖(s - 1) ^ pole σ τ * P.L σ τ s‖ ≤ Y ^ c := by
  choose c hc using P.convexity
  refine ⟨2 + (1 + K + K + 2 * (2 * K * K)), ?_⟩
  filter_upwards [eventually_ge_atTop 1, (eventually_all_finset (Finset.Iic (K, K))).2 fun m _ => eventually_ge_atTop (c m.1 m.2)]
    with Y Y1 big σ hσ τ hτ s s0 hs
  have H := hc _ _ σ τ hσ.1 hτ.1 rfl rfl s s0
  have le {σ τ} (hσ : σ ∈ F.small K Y) (hτ : τ ∈ F.small K Y) : F.conductor σ ^ F.rank τ ≤ Y ^ K :=
    (pow_le_pow_left₀ (by linarith [P.four_le_conductor σ]) hσ.2.2 _).trans (pow_le_pow_right₀ Y1 hτ.2.1)
  have := P.four_le_conductor σ
  have := P.four_le_conductor τ
  have le' : (1 + ‖s‖) ^ (2 * F.rank σ * F.rank τ) ≤ (Y ^ 2) ^ (2 * K * K) :=
    (pow_le_pow_left₀ (by positivity) hs _).trans (pow_le_pow_right₀ (one_le_pow₀ Y1) (by grw [hσ.2.1, hτ.2.1]))
  grw [show c _ _ ≤ Y from big (_, _) (Finset.mem_Iic.2 ⟨hσ.2.1, hτ.2.1⟩), le hσ hτ, le hτ hσ, le'] at H
  refine le_trans ?_ ((mul_le_mul hs H (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
  split_ifs with e
  · have : s + 1 ≠ 0 := fun h => by have := congrArg Complex.re h; simp at this; linarith
    grw [← show ‖s + 1‖ ≤ 1 + ‖s‖ by simpa [add_comm] using norm_add_le s 1, ← norm_mul]
    rw [← mul_assoc, mul_div_cancel₀ _ this, e, pole_self, pow_one]
  · rw [pole_of_ne e, pow_zero]; exact le_mul_of_one_le_left (norm_nonneg _) (by simp)

theorem abs_re_sub_le {s : ℂ} {t r : ℝ} (h : s ∈ closedBall (2 + t * I) r) : |s.re - 2| ≤ r := by
  simpa using (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 h)

structure IsExpansion (σ τ : F.Form) (t B : ℝ) (Z : Multiset ℂ) (h : ℂ → ℂ) : Prop where
  mem : ∀ ρ ∈ Z, ρ ∈ closedBall (2 + t * I) (3 / 2) ∧ ρ.re < 1 ∧ P.L σ τ ρ = 0
  count : ∀ ρ ∈ closedBall (2 + t * I) (3 / 2), σ ≠ τ ∨ ρ ≠ 1 → analyticOrderAt (P.L σ τ) ρ = Z.count ρ
  card : Z.card ≤ B
  analytic : AnalyticOnNhd ℂ h (closedBall (2 + t * I) (3 / 2))
  bound : ∀ s ∈ closedBall (2 + t * I) (5 / 4), ‖h s‖ ≤ B
  eq : ∀ s ∈ closedBall (2 + t * I) (3 / 2), σ ≠ τ ∨ s ≠ 1 → P.L σ τ s ≠ 0 →
    -logDeriv (P.L σ τ) s = pole σ τ * (s - 1)⁻¹ - (Z.map fun ρ => (s - ρ)⁻¹).sum + h s

variable [IsImaginaryQuadratic k]

theorem exists_expansion (K : ℕ) : ∃ C > 0, ∀ᶠ Y in atTop, ∀ σ ∈ F.small K Y, ∀ τ ∈ F.small K Y, ∀ t, |t| ≤ 2 * Y →
    ∃ Z h, IsExpansion P σ τ t (C * log Y) Z h := by
  obtain ⟨C, C0, H⟩ := landau (r' := 5 / 4) (r := 3 / 2) (R := 2) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨c, up⟩ := exists_upper P K
  obtain ⟨b, b0, low⟩ := exists_lower P K
  refine ⟨C * (c + 1 : ℕ), by positivity, ?_⟩
  filter_upwards [up, eventually_ge_atTop 4, eventually_ge_atTop (1 / b)] with Y up Y4 Yb σ hσ τ hτ t ht
  obtain ⟨E, hE, E0, e⟩ := exists_entire P hσ.1 hτ.1
  obtain ⟨β, R⟩ := P.rankinSelberg σ τ hσ.1 hτ.1
  have top : closedBall (2 + t * I) 2 ⊆ {s | ‖E s‖ ≤ Y ^ c} := by
    have cl : IsClosed {s | ‖E s‖ ≤ Y ^ c} := isClosed_le (continuous_iff_continuousAt.2 fun s => (hE s).continuousAt).norm continuous_const
    rw [← closure_ball _ two_ne_zero]
    refine closure_minimal (((dense_compl_singleton 1).open_subset_closure_inter isOpen_ball).trans (closure_minimal (fun s hs => ?_) cl)) cl
    have m := ball_subset_closedBall hs.1
    have n : ‖2 + t * I‖ ≤ 2 + |t| := by simpa using norm_add_le 2 (t * I)
    change ‖E s‖ ≤ _
    rw [(e s (.inr hs.2)).eq_of_nhds]
    exact up σ hσ τ hτ s (by linarith [(abs_le.1 (abs_re_sub_le m)).1]) (by nlinarith [norm_le_of_mem_closedBall m])
  have centre : b ≤ ‖E (2 + t * I)‖ := by
    rw [(e _ (.inr (by simp [Complex.ext_iff]))).eq_of_nhds, norm_mul, norm_pow]
    exact (low σ τ hσ.1 hτ.1 hσ.2.1 hτ.2.1 _ (by simp)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (le_trans (by norm_num) (Complex.re_le_norm _))))
  obtain ⟨Z, h, L⟩ := H E (2 + t * I) ((c + 1 : ℕ) * log Y) (mul_pos (by positivity) (log_pos (by linarith))) (fun s _ => hE s)
    (E0 _ (by simp)) fun s hs => le_trans (top hs) (by
      rw [exp_nat_mul, exp_log (by linarith), pow_succ, mul_assoc]
      exact le_mul_of_one_le_right (by positivity) (by grw [← centre]; exact (div_le_iff₀ b0).1 Yb))
  have unit {s : ℂ} (n : σ ≠ τ ∨ s ≠ 1) : (s - 1) ^ pole σ τ ≠ 0 :=
    n.elim (fun n => by simp [pole_of_ne n]) fun n => pow_ne_zero _ (sub_ne_zero.2 n)
  rw [← mul_assoc] at L
  refine ⟨Z, -h, fun ρ m => ?_, fun ρ m n => ?_, L.card, L.analytic.neg, by simpa only [Pi.neg_apply, norm_neg] using L.bound, fun s m n L0 => ?_⟩
  · obtain ⟨m, z⟩ := (L.mem ρ).1 m
    have lt : ρ.re < 1 := not_le.1 fun h => E0 ρ h z
    have n : σ ≠ τ ∨ ρ ≠ 1 := .inr (by rintro rfl; simp at lt)
    exact ⟨m, lt, (mul_eq_zero.1 ((e ρ n).eq_of_nhds.symm.trans z)).resolve_left (unit n)⟩
  · have A : AnalyticAt ℂ (fun s : ℂ => (s - 1) ^ pole σ τ) ρ := by fun_prop
    rw [← L.count ρ m, analyticOrderAt_congr (e ρ n)]
    exact ((analyticOrderAt_mul A (R.analytic ρ n)).trans (by rw [A.analyticOrderAt_eq_zero.2 (unit n), zero_add])).symm
  · have := L.eq s m ((e s n).eq_of_nhds ▸ mul_ne_zero (unit n) L0)
    rw [show logDeriv E s = logDeriv (fun s => (s - 1) ^ pole σ τ * P.L σ τ s) s from congrArg₂ (· / ·) (e s n).deriv_eq (e s n).eq_of_nhds,
      logDeriv_fun_mul (f := fun s => (s - 1) ^ pole σ τ) s (unit n) L0 (by fun_prop) (R.analytic s n).differentiableAt,
      logDeriv_fun_pow (by fun_prop), show logDeriv (· - 1) s = (s - 1)⁻¹ by simp [logDeriv_apply]] at this
    rw [Pi.neg_apply]; linear_combination -this

theorem exists_naive (K : ℕ) : ∃ r ∈ Set.Ioc (1 : ℝ) (5 / 4), ∃ C > 0, ∀ᶠ Y in atTop, ∀ σ ∈ F.small K Y, ∀ τ ∈ F.small K Y,
    Conv (naive F σ τ) 1 ∧ ∀ t, |t| ≤ 2 * Y → ∃ Z h₀ h, IsExpansion P σ τ t (C * log Y) Z h₀ ∧ ∀ s ∈ closedBall (2 + t * I) r,
      AnalyticAt ℂ h s ∧ ‖h s‖ ≤ C * log Y ∧
      (1 < s.re → dir (naive F σ τ) s = pole σ τ * (s - 1)⁻¹ - (Z.map fun ρ => (s - ρ)⁻¹).sum + h s) := by
  obtain ⟨C, C0, H⟩ := exists_expansion P K
  obtain ⟨C', C0', H'⟩ := sum_change_le P K
  obtain ⟨r, r1, hr⟩ := exists_between (show (1 : ℝ) < min (5 / 4) (1 + 1 / (K ^ 2 + 1 : ℝ)) from
    lt_min (by norm_num) (lt_add_of_pos_right _ (by positivity)))
  rw [lt_min_iff] at hr
  refine ⟨r, ⟨r1, hr.1.le⟩, C + C', by positivity, ?_⟩
  filter_upwards [H, tendsto_log_atTop.eventually_ge_atTop 0] with Y H Y0 σ hσ τ hτ
  obtain ⟨β, R⟩ := P.rankinSelberg σ τ hσ.1 hτ.1
  obtain ⟨conv, small⟩ := conv_of_sum_le (H' Y σ hσ τ hτ _ _ R)
  refine ⟨fun y hy => ((conv y (by linarith)).add (conv_true R y hy)).of_nonneg_of_le (fun _ => by positivity) fun n => ?_, fun t ht => ?_⟩
  · rw [← add_mul]; gcongr; exact norm_le_norm_sub_add _ _
  obtain ⟨Z, h, E⟩ := H σ hσ τ hτ t ht
  have le : C * log Y ≤ (C + C') * log Y := by gcongr; linarith
  refine ⟨Z, h, h + dir (naive F σ τ - mangoldt (powerSums β)),
    { E with card := E.card.trans le, bound := fun s hs => (E.bound s hs).trans le }, fun s hs => ?_⟩
  have re : 1 - 1 / (K ^ 2 + 1) < s.re := by linarith [(abs_le.1 (abs_re_sub_le hs)).1]
  have m := closedBall_subset_closedBall (show r ≤ 3 / 2 by linarith) hs
  refine ⟨(E.analytic s m).add (conv.analyticAt re), ?_, fun s1 => ?_⟩
  · rw [add_mul]; exact norm_add_le_of_le (E.bound s (closedBall_subset_closedBall hr.1.le hs)) (small s re.le)
  · have n : σ ≠ τ ∨ s ≠ 1 := .inr (by rintro rfl; simp at s1)
    rw [Pi.add_apply, ← add_assoc, ← E.eq s m n (ne_zero_of_one_le P hσ.1 hτ.1 s1.le n), ← dir_true R s1, dir, dir, dir,
      ← ((conv_true R).summable s1).tsum_add (conv.summable re)]
    exact tsum_congr fun n => by simp only [shift, Pi.sub_apply]; ring

end AutomorphicGLn.Converse.Zeros
