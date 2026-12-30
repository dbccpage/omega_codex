import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.NearbyPoints.RescaledBoxes
import Gln.GaussianModel.SteinbergRankThree.Coordinates.ManySolutions.NearbyPoints.Columns

namespace SteinbergRankThree.Coordinates.Many.Near
open Filter Topology GaussianFoundations Maass RankTwoForms Half Real

variable [Datum] {σ : Scale} (K : Lin) [Tensor K] [ValuedField K] [AdicField σ K]

theorem _root_.SteinbergRankThree.Coordinates.Many.exists_near
    {z₀ : Fin 3 → Cl} (h : LinearIndependent ℚ_[ℓ] z₀) {v : Fin 3 → Fin 3 → Cl} (b : LinearIndependent Cl v) {𝕜 : Coef}
    (k : ∀ l, z₀ l ∈ 𝕜) (k' : ∀ j l, v j l ∈ 𝕜) {w : ℝ} (p : 0 < w) : ∃ C ≥ 0,
    ∀ {α : Type} [Finite α] (Y : α → K.Sub Unit) {A : α → Addr → ℝ} {V H M}, IsCompact V → Window V H A → 0 ≤ M → ∀ᶠ m : ℕ in atTop,
      ∀ (g : G) {T t : ℕ} {z}, 0 < T → 0 < t → ‖z - z₀‖ ≤ exp (-(M / t + C)) → length Y M (point z (fun _ : σ => m) w (seen g A)) ≤
        ((T + t) / T) ^ 3 * (1 - passing 𝕜 Y (thick z₀ v (T + t) (fun _ : σ => m) w (seen g A))) * (M + C) + C := by
  obtain ⟨B, d⟩ := exists_hasBoundedDistortion h
  have pB := d.pos
  obtain ⟨C₁, c₁, bound⟩ := exists_coeff_le σ d w
  obtain ⟨C₂, -, thin⟩ := exists_thin K B p
  obtain ⟨c, pc, coords⟩ := exists_coordinates b
  obtain ⟨ρ, pρ, lρ⟩ := NormedField.exists_norm_lt Cl (r := 1 / (B * ‖v‖ + 1)) (by positivity)
  rw [lt_div_iff₀ (by positivity)] at lρ
  obtain ⟨L, big⟩ := NormedField.exists_one_lt_norm Cl
  have small (c : ℝ) {δ : ℝ} (p : 0 < δ) : ∀ᶠ C in atTop, c * exp (-C) < δ := (tendsto_exp_neg_atTop_nhds_zero.const_mul c).eventually_lt_const (by simpa)
  obtain ⟨C, ⟨l₁, l₂⟩, lB, lc⟩ := (((eventually_ge_atTop C₁).and (eventually_ge_atTop C₂)).and
    ((small B one_pos).and (small c (δ := exp (-C₁) / ‖L‖ * ‖ρ‖) (by positivity)))).exists
  refine ⟨C, c₁.trans l₁, fun {α} _ Y A V H M cV win pM => (thin Y cV win pM).mono fun m thin g T t z pT pt close => ?_⟩
  have pMt : 0 ≤ M / t := by positivity
  have near : B * ‖z - z₀‖ < 1 := lB.trans_le' (by grw [close]; gcongr; linarith)
  obtain ⟨θ, nθ, upper, lower, -⟩ := rescale_to_shell big (exp_pos (-(M / t + C₁))) (one_ne_zero (α := Cl))
  rw [smul_eq_mul, mul_one] at upper lower
  have lθ : ‖θ‖ ≤ 1 := upper.le.trans (exp_le_one_iff.2 (by linarith))
  have n := mul_ne_zero nθ (norm_pos_iff.1 pρ)
  obtain ⟨s, ls, es⟩ := coords n (x := z - z₀) <| calc
    _ ≤ exp (-(M / t)) * (c * exp (-C)) := by grw [close, neg_add, exp_add, mul_left_comm]
    _ ≤ _ := by grw [lc.le, norm_mul, ← lower, neg_add, exp_add, mul_div_assoc, mul_assoc]
  obtain ⟨𝕜', ⟨le, kρ⟩, kz, ks⟩ := (((eventually_ge_atTop 𝕜).and (Coef.eventually_mem (θ * ρ))).and
    ((eventually_all.2 fun l => Coef.eventually_mem (z l)).and (eventually_all.2 fun l => Coef.eventually_mem (s l)))).exists
  have k₀ (l) : z₀ l ∈ 𝕜' := le (k l)
  have kv (j l) : ((θ * ρ) • v) j l ∈ 𝕜' := mul_mem kρ (le (k' j l))
  have whole {𝕜 : Coef} {v : Fin 3 → Fin 3 → Cl} (k : ∀ l, z₀ l ∈ 𝕜) (k' : ∀ j l, v j l ∈ 𝕜) :
      Over 𝕜 (box (fun i => (T + t) * σ.N i) (movingColumnTests σ z₀ z₀ v m w (seen g A))) :=
    (isFrame d (by simp) k k k').over (by positivity) p _ (T := T + t) ((σ.tendsto_N.eventually_gt_atTop 0).mono fun i _ => ⟨by positivity, by simp⟩)
  have decay : ∀ᶠ i in σ.𝒰, ∀ a r u e, ‖(movingColumnTests σ z₀ z₀ ((θ * ρ) • v) m w (seen g A) a i r u).coeff e‖ ≤ ‖θ‖ ^ e.degree * exp (C₁ * σ.N i) := by
    filter_upwards [bound m] with i bound a r u e
    grw [mul_smul, coeff_testMatrix_smul, norm_mul, norm_pow, bound (v := ρ • v) (by rw [norm_smul]; linarith)]
  obtain ⟨η, pη, thin⟩ := thin g (Fin 3) (‖(θ * ρ) • v‖ + 1)⁻¹ (by positivity)
  obtain ⟨q, lq⟩ := exists_nat_one_div_lt pη
  have side : ∀ᶠ i in σ.𝒰, σ.N i = (q + 1) * (σ.N i / (q + 1)) := (AdicField.dvd (K := K) q.succPNat).mono fun i h => (Nat.mul_div_cancel' h).symm
  have short : ∀ᶠ i in σ.𝒰, 0 < σ.N i / (q + 1) ∧ (σ.N i / (q + 1) : ℕ) ≤ η * σ.N i := by
    filter_upwards [side, σ.tendsto_N.eventually_gt_atTop 0] with i e o
    exact ⟨Nat.pos_of_mul_pos_left (e ▸ o), Nat.cast_div_le.trans (by grw [← lq.le]; simp [div_eq_inv_mul])⟩
  have frame := isFrame (σ := σ) (m := m) (w := w) d near k₀ kz kv
  have first := (abs_le.1 (thin frame short)).1
  have second := length_thin_le Y (M := M) ks ls (fun a i r u => by rw [← testMatrix_translate_eq_shifted, es, add_sub_cancel]; rfl) ?_ pT q.succ_pos side (whole k₀ kv)
    (frame.over (by positivity) p (seen g A) short)
  · have third := length_le_passing Y (M := M) (C := C) (whole k₀ kv) ?_ (by linarith)
    · have fourth := passing_le Y n (by grw [norm_mul, lθ]; nlinarith [mul_nonneg pB.le (norm_nonneg v)]) kρ (coeff_testMatrix_smul _) (whole k k')
        (whole k₀ fun j l => le (k' j l)) (whole k₀ kv)
      have : 0 ≤ M + C := by linarith
      grw [third, ← fourth, ← mul_assoc] at second
      exact le_trans (by linarith) (add_le_add second l₂)
    filter_upwards [decay] with i decay a r u
    rw [box, Matrix.of_apply, MvPolynomial.coeff_monomial_mul']
    split_ifs
    · grw [one_mul, decay, lθ, one_pow, one_mul, l₁]
    · simpa using exp_nonneg _
  filter_upwards [decay] with i decay a r u e l
  grw [decay, pow_le_pow_of_le_one (norm_nonneg θ) lθ l, upper.le, ← exp_nat_mul, ← exp_add]
  have o : (1 : ℝ) ≤ t := mod_cast pt
  have : (t * σ.N i : ℕ) * -(M / t + C₁) = -M * σ.N i - t * (C₁ * σ.N i) := by push_cast; field_simp; ring
  exact exp_le_exp.2 (by nlinarith [mul_nonneg c₁ (σ.N i).cast_nonneg])

end SteinbergRankThree.Coordinates.Many.Near
