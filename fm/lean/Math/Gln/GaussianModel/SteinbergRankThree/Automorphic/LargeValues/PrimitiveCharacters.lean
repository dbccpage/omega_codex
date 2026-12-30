import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeValues.UpperBounds

noncomputable section

namespace SteinbergRankThree.Analysis.Detect

open NumberField Filter Finset Real Sieve MeasureTheory ComplexConjugate
open Automorphic.Adjoint (le_sizeAt sizeAt_le)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {C M : ℝ} {k : (InfinitePlace F → ℝ) → ℂ}

variable (k) in
def term (X : ℝ) (c g : Ideal (𝓞 F) → ℂ) (𝔠 : Ideal (𝓞 F)) : ℝ :=
  ratio 𝔠 * ‖∑' ψ : {ψ ∈ evens 𝔠 | ψ.Primitive}, ∫ t, hat k ψ t * (poly X c ψ t * conj (poly X g ψ t))‖

def major (q : ℝ) (s : Ideal (𝓞 F) → ℂ) (ψ : Hecke F) (t : ℝ) : ℝ := max 1 √‖poly (q ^ 4) s ψ t‖

theorem one_le_major (q s) (ψ : Hecke F) (t) : 1 ≤ major q s ψ t := le_max_left ..

theorem sum_term [HasExpansion F] (tk : IsTest k) (o : 1 ≤ C) : ∃ K > 0, ∀ {q g s c R T f D}, Detector C q g s → R ≤ q ^ 200 → T ⊆ ideals F R → Upper R f D →
    (∀ ψ t, Good R ψ → ψ.𝔪 ∈ T → ψ.n = 0 → ‖poly (q ^ 350) c ψ t‖ * major q s ψ t / archSize ψ t ≤ f ψ t) → ∑ 𝔠 ∈ T, term k (q ^ 350) c g 𝔠 ≤ K * D := by
  obtain ⟨K₀, H⟩ := HasExpansion.hat_le 4 tk
  obtain ⟨K, _, l⟩ := exists_ge_ge 1 K₀
  refine ⟨K * (C + 2), by positivity, fun {q g s c R T f D} d r m u h => (u.mul _ (by positivity)).sum_le m
    (h := fun ψ t => hat k ψ t * (poly _ c ψ t * conj (poly _ g ψ t))) fun ψ t G m n => ?_⟩
  have a := one_le_archSize ψ t
  have b := one_le_major q s ψ t
  have : ‖poly (q ^ 350) g ψ t‖ ≤ C * archSize ψ t * major q s ψ t + 2 * archSize ψ t * major q s ψ t :=
    (d.le G.1 G.2.1 a (by grw [condAt, G.2.2, r])).trans (add_le_add (le_mul_of_one_le_right (by positivity) b) (by grw [← a, mul_one, major, ← le_max_right]))
  grw [← h ψ t G m n, norm_mul, norm_mul, Complex.norm_conj, this, H, l]
  field_simp; rfl

theorem mul_le_of_pos {r : ℝ} (o : 0 < r) (p h : ℝ) : p * h ≤ r⁻¹ * p ^ 2 + r * h ^ 2 := by
  field_simp; nlinarith [sq_nonneg (p - r * h), sq_nonneg p, sq_nonneg (r * h)]

theorem paley_zygmund_inequality {B p h a ρ : ℝ} (b : 0 < B) (z : 0 ≤ p) (o : 1 ≤ h) (l : 1 ≤ a) (r : 1 ≤ ρ) {P : Prop} [Decidable P] (H : a ≤ B → B⁻¹ ≤ p → P) :
    p * h / a ≤ B⁻¹ * (p ^ 2 + h ^ 4 + log ρ) + B ^ 3 * exp (B ^ 4) * if P then ρ⁻¹ else 0 := by
  have n := log_nonneg r
  split_ifs with m
  · have : B ^ 3 ≤ B⁻¹ * log ρ + B ^ 3 * exp (B ^ 4) * ρ⁻¹ := by
      obtain e | e := le_total ρ (exp (B ^ 4))
      · exact le_add_of_nonneg_of_le (by positivity) (by grw [← e]; field_simp; rfl)
      · exact le_add_of_le_of_nonneg (by grw [← e, log_exp]; field_simp; rfl) (by positivity)
    have s : B * h ^ 2 ≤ B⁻¹ * h ^ 4 + B ^ 3 := by linear_combination mul_le_of_pos b (h ^ 2) B
    grw [← l]; linear_combination mul_le_of_pos b p h + s + this
  grw [mul_zero, ← n, add_zero, add_zero]
  obtain e | e := le_total a B
  · grw [← l, div_one]
    exact mul_le_mul (le_of_not_ge (mt (H e) m)) (le_add_of_nonneg_of_le (sq_nonneg _) (le_self_pow₀ o (by simp))) (by positivity) (by positivity)
  grw [← e, div_eq_inv_mul]; gcongr
  nlinarith [pow_le_pow_right₀ o (show 2 ≤ 4 by simp), sq_nonneg (p - h)]

variable [HasHybrid F]

variable (F) in
theorem upper_major (o : 1 ≤ C) : ∃ K ≥ 0, ∀ R ≥ 1, ∀ {q g s}, Detector (F := F) C q g s → Upper R (major q s · · ^ 4) (K * (q ^ 4 + R ^ 2)) := by
  obtain ⟨K, _, h⟩ := upper_poly F
  refine ⟨K * (1 + C), by positivity, fun R r q g s d => ((h R r mass_one.le zero_le_one).add (h R r d.mass_le (by positivity))).mono (fun ψ t => ?_) ?_⟩
  · obtain e | e := max_choice 1 √‖poly (q ^ 4) s ψ t‖ <;> rw [major, e, pow_mul _ 2 2] <;> simp
  linear_combination K * one_le_pow₀ (n := 4) d.one_le

variable [HasExpansion F]

theorem imprimitive (tk : IsTest k) (o : 1 ≤ C) (z : 0 ≤ M) : ∃ K ≥ 0, ∀ {q g s c}, Detector C q g s → mass (q ^ 350) c ≤ M → ∀ x ≥ 1, x ≤ q ^ 200 →
    ∑ 𝔠 ∈ ideals F (q ^ 200 / x), term k (q ^ 350) c g 𝔠 ≤ K * q ^ 400 / x ^ (1.1 : ℝ) := by
  obtain ⟨K, _, H⟩ := sum_term tk o
  obtain ⟨D, _, P⟩ := upper_poly F
  obtain ⟨E, _, G⟩ := upper_major F o
  refine ⟨K * (2 * D * M + 2 * E), by positivity, fun {q g s c} d m x l b => ?_⟩
  have Q := d.one_le
  obtain ⟨r, r1, rfl⟩ : ∃ r ≥ 1, r ^ 200 = x := ⟨_, one_le_rpow l (by simp), rpow_inv_natCast_pow (by positivity) (by simp)⟩
  have R : 1 ≤ q ^ 200 / r ^ 200 := (one_le_div (by positivity)).2 b
  have rq : r ≤ q := le_of_pow_le_pow_left₀ (by simp) (by positivity) b
  refine (H d (div_le_self (by positivity) l) subset_rfl (((P _ R m (by positivity)).mul (r ^ 170)⁻¹ (by positivity)).add
    ((G _ R d).mul (r ^ 170) (by positivity))) fun ψ t _ _ _ => ?_).trans ?_
  · have := one_le_major q s ψ t
    grw [← one_le_archSize, div_one, ← pow_le_pow_right₀ this (show 2 ≤ 4 by simp)]
    exact mul_le_of_pos (by positivity) ..
  obtain ⟨u, u1, rfl⟩ : ∃ u ≥ 1, q = r * u := ⟨q / r, (one_le_div (by positivity)).2 rq, by field_simp⟩
  have e (n) (h : n ≤ 400) : (r * u) ^ n + ((r * u) ^ 200 / r ^ 200) ^ 2 ≤ 2 * (r ^ n * u ^ 400) := by
    rw [← div_pow, mul_div_cancel_left₀ _ (by positivity), ← pow_mul, two_mul, mul_pow]
    exact add_le_add (by gcongr) (le_mul_of_one_le_left (by positivity) (one_le_pow₀ r1))
  grw [e 350 (by simp), e 4 (by simp), pow_le_pow_right₀ r1 (show 4 ≤ 10 by simp), ← rpow_natCast_mul (by positivity),
    show ((200 : ℕ) * 1.1 : ℝ) = (220 : ℕ) by norm_num, rpow_natCast]
  field_simp; rfl

theorem primitive [IsTotallyReal F] [HasSieve F] (S : Finset (Place F)) (tk : IsTest k) (o : 1 ≤ C) (M : ℝ) {ε : ℝ} (p : 0 < ε) : ∃ K > 0, ∀ᶠ B in atTop,
    ∀ {q g s c}, Detector C q g s → mass (q ^ 350) c ≤ M → ∀ T ⊆ rough S (q ^ 200), (∀ 𝔮 ∈ T, q ^ 200 ≤ B * Ideal.absNorm 𝔮) →
      ∑ 𝔠 ∈ T, term k (q ^ 350) c g 𝔠 ≤ q ^ 400 * (ε + K * share S B (q ^ 200) fun ψ t => B⁻¹ ≤ ‖poly (q ^ 350) c ψ t‖) := by
  obtain ⟨K, _, H⟩ := sum_term tk o
  obtain ⟨D, _, P⟩ := upper_poly F
  obtain ⟨E, _, G⟩ := upper_major F o
  obtain ⟨L, _, W⟩ := upper_log F
  obtain ⟨b, _, l⟩ := exists_ge_ge 1 (K * (2 * D * M + 2 * E + L) / ε)
  refine ⟨K * (b ^ 3 * exp (b ^ 4)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * b)] with B u q g s c d m T r big
  have Q := d.one_le
  have R := one_le_pow₀ (n := 200) Q
  refine (H d le_rfl (r.trans (filter_subset ..)) (((((P _ R m (by positivity)).add (G _ R d)).add (W _ R)).mul b⁻¹ (by positivity)).add
    ((upper_share S B (by positivity) (P := fun ψ t => B⁻¹ ≤ ‖poly (q ^ 350) c ψ t‖) fun ψ => (isClosed_le continuous_const (by fun_prop)).measurableSet).mul
      (b ^ 3 * exp (b ^ 4)) (by positivity))) fun ψ t g m n => ?_).trans ?_
  · refine @paley_zygmund_inequality _ _ _ _ _ (by positivity) (norm_nonneg _) (one_le_major ..) (one_le_archSize ..) (one_le_ratio ψ) _ (_) fun a e => ?_
    have := height_le g.2.1 t
    refine ⟨⟨g.1, g.2.2, big _ m, (mem_filter.1 (r m)).2, n, g.2.1.first, fun w => ?_⟩, by linarith, e.trans' (by gcongr; linarith)⟩
    have := (le_sizeAt ψ t w).trans (sizeAt_le ..)
    rw [IsTotallyReal.mult_eq, Nat.cast_one, div_one, abs_sub_comm] at this
    linarith [abs_sub_abs_le_abs_sub (ψ.t w) t]
  have := (mass_nonneg ..).trans m
  rw [div_le_comm₀ p (by positivity)] at l
  linear_combination q ^ 400 * l + K / b * D * M * pow_le_pow_right₀ Q (show 350 ≤ 400 by simp) + K / b * E * pow_le_pow_right₀ Q (show 4 ≤ 400 by simp)

end SteinbergRankThree.Analysis.Detect
