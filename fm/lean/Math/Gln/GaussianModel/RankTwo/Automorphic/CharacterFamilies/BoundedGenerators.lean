import Gln.GaussianModel.RankTwo.Automorphic.CharacterFamilies.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Basic
import Gln.GaussianModel.Foundations.Hecke.LFunctions.Unfolding

noncomputable section
namespace Automorphic.Family
open NumberField Finset Module Units.dirichletUnitTheorem
open Real (exp log)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {μ ν : 𝓞 F} {m : ℕ} {C D R t : ℝ}

theorem eq_zero_of_dvd (d : (m : 𝓞 F) ∣ μ) (lt : ∀ w : InfinitePlace F, w μ < m) : μ = 0 := by
  obtain ⟨z, rfl⟩ := d
  have (w : InfinitePlace F) : w z < 1 := lt_of_mul_lt_mul_left (by simpa using lt w) m.cast_nonneg
  by_contra n
  exact (this w₀).not_ge (InfinitePlace.one_le_of_lt_one (right_ne_zero_of_mul n) fun w _ => this w)

theorem injOn_ball (h : 2 * R < m) : Set.InjOn (Ideal.Quotient.mk (.span {(m : 𝓞 F)})) {μ : 𝓞 F | ∀ w : InfinitePlace F, w μ ≤ R} :=
  fun μ a ν b e => sub_eq_zero.1 <| eq_zero_of_dvd (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 e)) fun w =>
    (w.1.sub_le_add (μ : F) ν).trans_lt (show w μ + w ν < m by linarith [a w, b w])

theorem card_residues (m : ℕ) : Nat.card (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) = m ^ finrank ℚ F := by
  rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_natCast, RingOfIntegers.rank]

theorem finite_residues (h : m ≠ 0) : Finite (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) := Nat.finite_of_card_ne_zero (by simp [card_residues, h])

variable (F) in
def ball (R : ℝ) : Finset (𝓞 F) :=
  have := finite_residues (F := F) ⌊2 * R⌋₊.succ_ne_zero
  ((Set.toFinite _).of_finite_image (injOn_ball (F := F) (Nat.lt_succ_floor (2 * R)))).toFinset

theorem mem_ball : μ ∈ ball F R ↔ ∀ w : InfinitePlace F, w μ ≤ R := by simp [ball]

theorem card_ball (h : 1 ≤ R) : #(ball F R) ≤ (3 * R) ^ finrank ℚ F := by
  have := finite_residues (F := F) ⌊2 * R⌋₊.succ_ne_zero
  have := Nat.card_le_card_of_injective _ ((injOn_ball (F := F) (Nat.lt_succ_floor (2 * R))).mono (s₁ := ball F R) fun _ => mem_ball.1).injective
  rw [card_residues, Nat.card_coe_set_eq, Set.ncard_coe_finset] at this
  grw [this]; push_cast; gcongr
  linarith [Nat.floor_le (a := 2 * R) (by linarith)]

theorem prod_place (μ : 𝓞 F) : ∏ w : InfinitePlace F, w μ ^ w.mult = (Ideal.span {μ}).absNorm := by
  rw [InfinitePlace.prod_eq_abs_norm, ← GaussianFoundations.Statement.Hecke.absNorm_span, Rat.cast_natCast]

theorem card_factors {Q : ℝ} (p : 0 ≤ Q) (n : μ ≠ 0) (h : μ ∈ ball F R) (le : R ^ finrank ℚ F ≤ 2 ^ m * Q ^ 2) :
    #{𝔮 ∈ moduli F Q | μ ∈ 𝔮.asIdeal} ≤ m + 2 := by
  set s := {𝔮 ∈ moduli F Q | μ ∈ 𝔮.asIdeal}
  have d : ∏ 𝔮 ∈ s, 𝔮.asIdeal ∣ .span {μ} := prod_dvd_of_coprime (fun v _ w _ n => isCoprime_place.2 (by simpa))
    fun v h => Ideal.dvd_span_singleton.2 (mem_filter.1 h).2
  refine (pow_le_pow_iff_right₀ (a := max 2 Q) (by simp)).1 ?_
  calc _ ≤ ∏ 𝔮 ∈ s, (pnorm 𝔮 : ℝ) := by
        rw [← prod_const]; gcongr with v h; exact max_le (two_le_pnorm v) (mem_moduli.1 (mem_filter.1 h).1).2.1
    _ ≤ _ := by simpa only [map_prod, Nat.cast_prod, ← prod_place] using absNorm_le_of_dvd (by simpa) d
    ∏ w : InfinitePlace F, w μ ^ w.mult ≤ ∏ w : InfinitePlace F, R ^ w.mult := by gcongr with w; exact mem_ball.1 h w
    _ ≤ _ := by rw [prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, pow_add]; grw [le]; gcongr <;> simp

variable (F) in
def box (C t : ℝ) : Finset (𝓞 F) := {μ ∈ ball F (exp (C + t)) | μ ≠ 0 ∧ ∀ w : InfinitePlace F, |log (w μ) - t| ≤ C}

theorem mem_box : μ ∈ box F C t ↔ μ ≠ 0 ∧ ∀ w : InfinitePlace F, |log (w μ) - t| ≤ C := mem_filter.trans <| and_iff_right_of_imp fun h =>
  mem_ball.2 fun w => Real.le_exp_of_log_le (by linarith [le_of_abs_le (h.2 w)])

theorem mem_box' : μ ∈ box F C t ↔ ∀ w : InfinitePlace F, (exp t)⁻¹ * w μ ∈ Set.Icc (exp (-C)) (exp C) := by
  rcases eq_or_ne μ 0 with rfl | n
  · simp [mem_box, (Real.exp_pos _).not_ge]
  refine mem_box.trans ((and_iff_right n).trans (forall_congr' fun w => ?_))
  conv_rhs => rw [← Real.exp_log (x := w μ) (w.pos_iff.2 (by simpa)), inv_mul_eq_div, ← Real.exp_sub]
  simp only [abs_le, Set.mem_Icc, Real.exp_le_exp]

theorem box_mono (h : C ≤ D) : box F C t ⊆ box F D t := fun _ m => mem_box.2 ((mem_box.1 m).imp_right fun k w => (k w).trans h)

theorem sub_mem_ball (a : μ ∈ ball F R) (b : ν ∈ ball F R) : μ - ν ∈ ball F (2 * R) := mem_ball.2 fun w =>
  (w.1.sub_le_add (μ : F) ν).trans (show w μ + w ν ≤ _ by linarith [mem_ball.1 a w, mem_ball.1 b w])

theorem mem_box_of (p : 0 ≤ C) (n : μ ≠ 0) (h : ∀ w : InfinitePlace F, w ≠ w₀ → |log (w μ) - t| ≤ C)
    (d : |log (Ideal.span {μ}).absNorm - finrank ℚ F * t| ≤ D) : μ ∈ box F (D + finrank ℚ F * C) t := by
  refine mem_box.2 ⟨n, fun w => ?_⟩
  rcases ne_or_eq w w₀ with k | rfl
  · exact le_add_of_nonneg_of_le ((abs_nonneg _).trans d) ((h w k).trans (le_mul_of_one_le_left p (mod_cast finrank_pos)))
  have e : ∑ w : InfinitePlace F, w.mult * (log (w μ) - t) = log (Ideal.span {μ}).absNorm - finrank ℚ F * t := by
    rw [← prod_place, Real.log_prod (by simp [n]), ← InfinitePlace.sum_mult_eq]; simp [mul_sub, sum_mul]
  have l : |∑ w ∈ univ.erase (w₀ : InfinitePlace F), w.mult * (log (w μ) - t)| ≤ finrank ℚ F * C := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, sum_mul]
    refine (abs_sum_le_sum_abs ..).trans (.trans (sum_le_sum fun w m => ?_) (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity))
    grw [abs_mul, Nat.abs_cast, h w (ne_of_mem_erase m)]
  rw [← add_sum_erase _ _ (mem_univ w₀), ← eq_sub_iff_add_eq] at e
  refine (le_mul_of_one_le_left (abs_nonneg _) (InfinitePlace.one_le_mult (w := (w₀ : InfinitePlace F)))).trans ?_
  rw [← Nat.abs_cast, ← abs_mul, e]; exact (abs_sub ..).trans (add_le_add d l)

variable (F) in
theorem exists_generator (D : ℝ) : ∃ C, ∀ t, ∀ μ : 𝓞 F, μ ≠ 0 → |log (Ideal.span {μ}).absNorm - finrank ℚ F * t| ≤ D →
    ∃ ν ∈ box F C t, Ideal.span {μ} = .span {ν} := by
  obtain ⟨S, T, b⟩ := GaussianFoundations.Statement.Hecke.exists_tile F
  obtain ⟨C, p, b⟩ := b.exists_pos_norm_le
  refine ⟨D + finrank ℚ F * C, fun t μ n d => ?_⟩
  obtain ⟨⟨_, u, _, rfl⟩, h, -⟩ := T.unique fun w => w.1.mult * (t - log (w.1 μ))
  have e := (Ideal.span_singleton_mul_left_unit u.toMul.isUnit μ).symm
  refine ⟨_, mem_box_of p.le (by simpa) (fun w k => ?_) (e ▸ d), e⟩
  have : |w.mult * (t - log (w μ)) - w.mult * log (w u.toMul)| ≤ C := (norm_le_pi_norm _ (⟨w, k⟩ : {w // w ≠ w₀})).trans (b _ h)
  rw [← mul_sub, abs_mul, Nat.abs_cast, sub_sub, abs_sub_comm, add_comm, ← Real.log_mul (by simp) (by simpa)] at this
  simpa using (le_mul_of_one_le_left (abs_nonneg _) w.one_le_mult).trans this

end Automorphic.Family
