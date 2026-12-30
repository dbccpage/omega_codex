import Gln.GaussianModel.RankTwo.BaseChange.ClassCalculus.NefClasses

namespace RankTwoForms.Algebraicity₂.Narrow
open GaussianFoundations Surf
open scoped RealInnerProductSpace

variable {k : Lin} [Tensor k] [Complete k] {S : Surf k} {M R c q A A₀ A₁ : S.SystemClass₂} {θ η κ σ : ℝ}

theorem abs_fst_le (α : S.SystemClass₂) (i) : |α.1 i| ≤ ‖α‖ := (norm_le_pi_norm α.1 i).trans (norm_fst_le α)

theorem fst_le (α : S.SystemClass₂) (i) : α.1 i ≤ ‖α‖ := le_of_abs_le (abs_fst_le α i)

theorem norm_le_dot {Δ : S.Prim} (m : Nef M) (n : Nef c) (d : ‖Δ‖ ≤ 1) (p : 0 ≤ θ) (meets : θ * ‖M‖ ≤ ⟪M.2, Δ⟫) (blind : ⟪c.2, Δ⟫ = 0) :
    θ ^ 2 / 2 * ‖M‖ * ‖c‖ ≤ dot M c := by
  obtain z | z := (norm_nonneg M).eq_or_lt
  · simpa [← z] using m.dot_nonneg n
  set D := M.2 - ⟪M.2, Δ⟫ • Δ with e
  have a : ‖D‖ ^ 2 ≤ M.1 0 * M.1 1 - (θ * ‖M‖) ^ 2 := by
    rw [e, norm_sub_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs, sq_abs]
    linarith [m.norm_snd_sq_le, pow_le_pow_left₀ (by positivity) meets 2, mul_le_of_le_one_right (sq_nonneg ⟪M.2, Δ⟫) (pow_le_one₀ (n := 2) (norm_nonneg _) d)]
  have b : ⟪M.2, c.2⟫ ≤ ‖D‖ * ‖c.2‖ := by
    simpa [e, inner_sub_left, inner_smul_left, real_inner_comm c.2 Δ, blind] using real_inner_le_norm D c.2
  set t := θ ^ 2 / 2 * ‖M‖ with et
  have t0 : 0 ≤ t := by positivity
  rw [show (θ * ‖M‖) ^ 2 = 2 * t * ‖M‖ by rw [et]; ring] at a
  have m₀ := fst_le M 0; have m₁ := fst_le M 1; have c₀ := n.fst_nonneg 0; have c₁ := n.fst_nonneg 1
  have u : 0 ≤ M.1 0 - t := by nlinarith [sq_nonneg ‖D‖, m.fst_nonneg 0]
  have v : 0 ≤ M.1 1 - t := by nlinarith [sq_nonneg ‖D‖, m.fst_nonneg 1]
  have : 2 * (‖D‖ * ‖c.2‖) ≤ (M.1 0 - t) * c.1 1 + (M.1 1 - t) * c.1 0 := two_mul_le_add_of_sq_le_mul (by positivity) (by positivity) <| by
    have : ‖D‖ ^ 2 * ‖c.2‖ ^ 2 ≤ (M.1 0 - t) * (M.1 1 - t) * (c.1 0 * c.1 1) := mul_le_mul (by nlinarith) n.norm_snd_sq_le (by positivity) (by positivity)
    linarith
  unfold dot
  linarith [mul_le_mul_of_nonneg_left n.norm_le t0]

theorem dot_rest_le (m : Nef M) (n : Nef q) (n₁ : Nef A₁) (l : A₁ ≼ A) (lo : c + κ • A₀ ≼ q) (hi : q ≼ c + κ • A) (k0 : 0 ≤ κ) (k1 : κ ≤ σ) (p : 0 < θ)
    (ample : θ * ‖M‖ * ‖c‖ ≤ dot M c) (small : dot M (q - κ • A₁) ≤ 2 * η * σ)
    (rest : ‖R‖ ≤ ‖M‖ ∧ ‖R‖ * ‖A₁ - A₀‖ ≤ η ∧ ‖R‖ * ‖(A - A₁).1‖ ≤ η ∧ ‖R.2‖ * ‖A‖ ≤ η) : dot R (q - κ • A₁) ≤ (24 / θ + 8) * (η * σ) := by
  obtain ⟨r, r₀, r₁, r₂⟩ := rest
  have s0 := k0.trans k1
  have e0 : 0 ≤ η := le_trans (by positivity) r₀
  have a : ‖R‖ * ‖c‖ ≤ 6 * (η * σ) / θ := by
    have a := lo.dot m
    have b := (mul_le_mul_of_nonneg_left (le_of_abs_le (abs_dot_le M (A₁ - A₀))) k0).trans (mul_le_mul_of_nonneg_right k1 (by positivity))
    simp only [dot_add_right, dot_sub_right, dot_smul_right] at a b small
    have : ‖R‖ * (θ * ‖c‖ - 4 * σ * ‖A₁ - A₀‖) ≤ 2 * η * σ := by
      obtain h | h := le_total 0 (θ * ‖c‖ - 4 * σ * ‖A₁ - A₀‖)
      exacts [(mul_le_mul_of_nonneg_right r h).trans (by linarith), (mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _) h).trans (by positivity)]
    rw [le_div_iff₀ p]
    linarith [mul_le_mul_of_nonneg_left r₀ s0]
  have sc {x y : ℝ} (h : |x| ≤ y) : κ * x ≤ σ * y := (mul_le_mul_of_nonneg_left (le_of_abs_le h) k0).trans (mul_le_mul_of_nonneg_right k1 ((abs_nonneg _).trans h))
  have hi i : q.1 i ≤ c.1 i + κ * A.1 i := hi.fst i
  have b i j : R.1 j * (q - κ • A₁).1 i ≤ ‖R‖ * (‖c‖ + σ * ‖A₁ - A₀‖ + σ * ‖(A - A₁).1‖) := by
    refine (le_abs_self _).trans ((abs_mul ..).trans_le (mul_le_mul (abs_fst_le ..) ?_ (abs_nonneg _) (norm_nonneg _)))
    have lo : c.1 i + κ * A₀.1 i ≤ q.1 i := lo.fst i
    have u : κ * (A₁.1 i - A₀.1 i) ≤ _ := sc (abs_fst_le (A₁ - A₀) i)
    have v : κ * (A.1 i - A₁.1 i) ≤ _ := sc (norm_le_pi_norm (A - A₁).1 i)
    have := abs_le.1 (abs_fst_le c i)
    change |q.1 i - κ * A₁.1 i| ≤ _
    rw [abs_le]; constructor <;> linarith [hi i, mul_nonneg s0 (norm_nonneg (A₁ - A₀)), mul_nonneg s0 (norm_nonneg (A - A₁).1)]
  have d : ‖(q - κ • A₁).2‖ ≤ ‖c‖ + 2 * σ * ‖A‖ := by
    have u : ‖(κ • A₁).2‖ ≤ (κ * A₁.1 0 + κ * A₁.1 1) / 2 := (n₁.smul k0).norm_snd_le
    have v i := mul_le_mul_of_nonneg_left (l.fst i) k0
    refine (norm_sub_le q.2 _).trans ?_
    linarith [n.norm_snd_le, hi 0, hi 1, fst_le c 0, fst_le c 1, v 0, v 1, sc (abs_fst_le A 0), sc (abs_fst_le A 1)]
  have d := (abs_le.1 ((abs_real_inner_le_norm R.2 _).trans (mul_le_mul_of_nonneg_left d (norm_nonneg _)))).1
  rw [dot, show (24 / θ + 8) * (η * σ) = 4 * (6 * (η * σ) / θ) + 8 * η * σ by ring]
  linarith [b 0 1, b 1 0, mul_le_mul_of_nonneg_right (norm_snd_le R) (norm_nonneg c),
    mul_le_mul_of_nonneg_left r₀ s0, mul_le_mul_of_nonneg_left r₁ s0, mul_le_mul_of_nonneg_left r₂ s0]

end RankTwoForms.Algebraicity₂.Narrow
