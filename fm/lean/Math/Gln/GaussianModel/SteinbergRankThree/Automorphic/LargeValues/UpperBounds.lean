import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeValues.DetectingPolynomial

noncomputable section

namespace SteinbergRankThree.Analysis.Detect

open NumberField Filter Finset Real Sieve MeasureTheory
open Automorphic (card_ideals_le summable_pnorm two_le_pnorm mem_primes absNorm_le_of_dvd sum_ideals_mul)
open Automorphic.Fourth.Resolve (totient_eq)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] {C D R : ℝ} {f g : Hecke F → ℝ → ℝ} {𝔠 : Ideal (𝓞 F)} {ψ : Hecke F}

def ratio (𝔠 : Ideal (𝓞 F)) : ℝ := 𝔠.absNorm / totient 𝔠

theorem ratio_nonneg (𝔠 : Ideal (𝓞 F)) : 0 ≤ ratio 𝔠 := by unfold ratio; positivity

theorem ratio_bounds (m : 𝔠 ∈ ideals F R) : 1 ≤ ratio 𝔠 ∧ ratio 𝔠 ≤ exp (∑ v ∈ primes F R, if v.asIdeal ∣ 𝔠 then 2 / pnorm v else 0) := by
  rw [mem_ideals] at m
  rw [ratio, totient_eq m.1 fun v d => mem_primes.2 ((absNorm_le_of_dvd m.1 d).trans m.2), div_mul_cancel_left₀ (absNorm_pos m.1).ne', ← prod_inv_distrib, exp_sum]
  have this (v : Place F) : (if v.asIdeal ∣ 𝔠 then 1 - (pnorm v : ℝ)⁻¹ else 1)⁻¹ ∈ Set.Icc 1 (exp (if v.asIdeal ∣ 𝔠 then 2 / pnorm v else 0)) := by
    have := two_le_pnorm v
    have : (0 : ℝ) < pnorm v - 1 := by linarith
    split
    · exact ⟨by field_simp; linarith, le_trans (by field_simp; nlinarith) (add_one_le_exp _)⟩
    simp
  exact ⟨one_le_prod₀ fun v _ => (this v).1, prod_le_prod₀ (fun v _ => zero_le_one.trans (this v).1) fun v _ => (this v).2⟩

theorem one_le_ratio (ψ : Hecke F) : 1 ≤ ratio ψ.𝔪 := (ratio_bounds (mem_ideals.2 ⟨ψ.ne_bot, le_rfl⟩)).1

variable (F) in
theorem sum_log_ratio : ∃ C ≥ 0, ∀ R ≥ 0, ∑ 𝔠 ∈ ideals F R, log (ratio 𝔠) ≤ C * R := by
  obtain ⟨C, _, h⟩ := card_ideals_le F
  obtain ⟨D, s⟩ := (summable_pnorm F one_lt_two).mul_left (2 * C)
  refine ⟨D, s.nonneg fun _ => by positivity, fun R r => ?_⟩
  grw [sum_le_sum fun 𝔠 m => (log_le_iff_le_exp (one_pos.trans_le (ratio_bounds m).1)).2 (ratio_bounds (R := R) m).2, sum_comm]
  refine (sum_le_sum fun v _ => ?_).trans (sum_le_hasSum _ (by intros; positivity) (s.mul_right R))
  rw [sum_ideals_mul v.ne_bot (by simp +contextual)]
  simp only [dvd_mul_right, ite_true, sum_const, nsmul_eq_mul, rpow_two]
  grw [h _ (by positivity)]; ring_nf; rfl

abbrev Good (R : ℝ) (ψ : Hecke F) : Prop := ψ.Primitive ∧ Sieve.Normal ψ ∧ ψ.𝔪.absNorm ≤ R

def Upper (R : ℝ) (f : Hecke F → ℝ → ℝ) (C : ℝ) : Prop := ∃ g : Hecke F → ℝ → ℝ, (∀ ψ, Good R ψ → Integrable (g ψ) ∧ ∀ t, f ψ t / archSize ψ t ^ 2 ≤ g ψ t) ∧
  ∀ s : Finset (Hecke F), (∀ ψ ∈ s, Good R ψ) → ∑ ψ ∈ s, ratio ψ.𝔪 * ∫ t, g ψ t ≤ C

namespace Upper

theorem mono (h : Upper R g C) (l : ∀ ψ t, f ψ t ≤ g ψ t) (c : C ≤ D) : Upper R f D :=
  h.imp fun _ h => ⟨fun ψ m => ⟨(h.1 ψ m).1, fun t => by grw [l, (h.1 ψ m).2]⟩, fun s m => (h.2 s m).trans c⟩

theorem add : Upper R f C → Upper R g D → Upper R (fun ψ t => f ψ t + g ψ t) (C + D)
  | ⟨u, a, b⟩, ⟨v, c, d⟩ => ⟨fun ψ t => u ψ t + v ψ t, fun ψ m => ⟨(a ψ m).1.add (c ψ m).1, fun t => by grw [add_div, (a ψ m).2, (c ψ m).2]⟩, fun s m => by
    grw [← b s m, ← d s m, ← sum_add_distrib]
    exact sum_le_sum fun ψ h => by rw [integral_add (a ψ (m ψ h)).1 (c ψ (m ψ h)).1, mul_add]⟩

theorem mul (D : ℝ) (p : 0 ≤ D) : Upper R f C → Upper R (fun ψ t => D * f ψ t) (D * C)
  | ⟨u, a, b⟩ => ⟨fun ψ t => D * u ψ t, fun ψ m => ⟨(a ψ m).1.const_mul D, fun t => by grw [mul_div_assoc, (a ψ m).2]⟩, fun s m => by
    grw [← b s m]; simp only [integral_const_mul, mul_sum, mul_left_comm, le_rfl]⟩

theorem sum_le (u : Upper R f C) {T : Finset (Ideal (𝓞 F))} (l : T ⊆ ideals F R) {h : Hecke F → ℝ → ℂ}
    (b : ∀ ψ t, Good R ψ → ψ.𝔪 ∈ T → ψ.n = 0 → ‖h ψ t‖ ≤ f ψ t / archSize ψ t ^ 2) :
    ∑ 𝔠 ∈ T, ratio 𝔠 * ‖∑' ψ : {ψ ∈ evens 𝔠 | ψ.Primitive}, ∫ t, h ψ t‖ ≤ C := by
  obtain ⟨g, i, u⟩ := u
  let a (𝔠 : Ideal (𝓞 F)) (ψ : Hecke F) : ℂ := {ψ ∈ evens 𝔠 | ψ.Primitive}.indicator (fun ψ => ratio 𝔠 * ∫ t, h ψ t) ψ
  have H (s : Finset (Hecke F)) : ∑ ψ ∈ s, ∑ 𝔠 ∈ T, ‖a 𝔠 ψ‖ ≤ C := by
    have G ψ (m : ψ ∈ {ψ ∈ s | ψ.𝔪 ∈ T ∧ ψ ∈ {φ ∈ evens ψ.𝔪 | φ.Primitive}}) : Good R ψ :=
      have ⟨_, t, e, p⟩ := mem_filter.1 m
      ⟨p, ⟨e.2.2, by simp [e.2.1]⟩, ((mem_ideals (X := R) (𝔫 := ψ.𝔪)).1 (l t)).2⟩
    refine le_trans ?_ (u _ G)
    rw [sum_filter]
    refine sum_le_sum fun ψ m => ?_
    split_ifs with n
    · have G := G ψ (mem_filter.2 ⟨m, n⟩)
      rw [sum_eq_single_of_mem _ n.1 fun 𝔠 _ e => norm_eq_zero.2 (Set.indicator_of_notMem (fun m => e m.1.1.symm) _)]
      simp only [a, Set.indicator_of_mem n.2, norm_mul, Complex.norm_of_nonneg (ratio_nonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_integral_le_of_norm_le (i ψ G).1 (.of_forall fun t => (b ψ t G n.1 n.2.1.2.1).trans ((i ψ G).2 t))) (ratio_nonneg _)
    exact (sum_eq_zero fun 𝔠 t => norm_eq_zero.2 (Set.indicator_of_notMem (fun m => n (by rw [m.1.1]; exact ⟨t, m⟩)) _)).le
  have s 𝔠 (m : 𝔠 ∈ T) : Summable (‖a 𝔠 ·‖) := (summable_of_sum_le (fun _ => by dsimp; positivity) H).of_nonneg_of_le (by simp)
    fun ψ => single_le_sum (f := (‖a · ψ‖)) (by simp) m
  refine (sum_le_sum fun 𝔠 m => ?_).trans (hasSum_le_of_sum_le (hasSum_sum fun 𝔠 m => (s 𝔠 m).hasSum) H)
  refine le_trans ?_ (norm_tsum_le_tsum_norm (s 𝔠 m))
  rw [← _root_.tsum_subtype, tsum_mul_left, norm_mul, Complex.norm_of_nonneg (ratio_nonneg _)]

end Upper

theorem integrable_size (n : Sieve.Normal ψ) : Integrable fun t => (archSize ψ t ^ 2)⁻¹ :=
  integrable_inv_one_add_sq.mono' (by fun_prop) <| .of_forall fun t => by
    grw [norm_of_nonneg (by positivity), ← height_le n]; gcongr; linarith [sq_abs t, abs_nonneg t]

theorem upper_share [HasSieve F] (S : Finset (Place F)) (B) (r : 0 < R) {P : Hecke F → ℝ → Prop} (m : ∀ ψ, MeasurableSet {t | P ψ t}) :
    Upper R (fun ψ t => if InFamily S B R ψ ∧ |t| ≤ B ∧ P ψ t then (ratio ψ.𝔪)⁻¹ else 0) (R ^ 2 * share S B R P) := by
  have m ψ : MeasurableSet {t | |t| ≤ B ∧ P ψ t} := (isClosed_le continuous_abs continuous_const).measurableSet.inter (m ψ)
  refine ⟨fun ψ t => (if ψ ∈ chars S B R then (ratio ψ.𝔪)⁻¹ else 0) * {t | |t| ≤ B ∧ P ψ t}.indicator 1 t, fun ψ _ => ⟨.const_mul ?_ _, fun t => ?_⟩, fun s _ => ?_⟩
  · exact (integrable_indicator_iff (m ψ)).2 ((continuous_const.integrableOn_Icc (a := -B) (b := B)).mono_set fun t m => abs_le.1 m.1)
  · have := ratio_nonneg ψ.𝔪
    refine (div_le_self (by dsimp; positivity) (one_le_pow₀ (one_le_archSize ..))).trans ?_
    by_cases h : InFamily S B R ψ <;> simp [chars, HasSieve.finite, Set.indicator, h]
  rw [share, mul_div_cancel₀ _ (by positivity)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := s)) (by simp))
  rw [← sum_ite_mem]
  refine sum_le_sum fun ψ _ => ?_
  rw [integral_const_mul, integral_indicator_one (m ψ)]
  split <;> simp [(one_pos.trans_le (one_le_ratio ψ)).ne']

variable (F) [HasHybrid F]

theorem upper_poly : ∃ C ≥ 0, ∀ R ≥ 1, ∀ {Z M} {c : Ideal (𝓞 F) → ℂ}, mass Z c ≤ M → 0 ≤ Z → Upper R (fun ψ t => ‖poly Z c ψ t‖ ^ 2) (C * (Z + R ^ 2) * M) := by
  obtain ⟨C₀, h⟩ := HasHybrid.weighted (F := F)
  obtain ⟨C, p, l⟩ := exists_ge_ge 0 C₀
  refine ⟨C, p, fun R r Z M c m z => ⟨_, fun ψ G => ⟨?_, fun _ => le_rfl⟩, fun s G => (h R r s G Z z c).trans ?_⟩⟩
  · obtain ⟨K, b⟩ := exists_poly_le Z c
    exact (integrable_size G.2.1).bdd_mul (c := K ^ 2) (by fun_prop) (.of_forall fun t => by grw [norm_pow, norm_norm, b])
  have := mass_nonneg Z c
  gcongr

theorem upper_log : ∃ C ≥ 0, ∀ R ≥ 1, Upper R (fun (ψ : Hecke F) _ => log (ratio ψ.𝔪)) (C * R ^ 2) := by
  obtain ⟨C₀, h⟩ := HasHybrid.count (F := F)
  obtain ⟨C, p, l⟩ := exists_ge_ge 0 C₀
  obtain ⟨D, _, H⟩ := sum_log_ratio F
  refine ⟨C * D, by positivity, fun R r => ⟨fun ψ t => log (ratio ψ.𝔪) * (archSize ψ t ^ 2)⁻¹,
    fun ψ G => ⟨(integrable_size G.2.1).const_mul _, fun _ => le_rfl⟩, fun s G => ?_⟩⟩
  grw [show C * D * R ^ 2 = C * R * (D * R) by ring, ← H R (by positivity), mul_sum,
    ← sum_fiberwise_of_maps_to (s := s) (t := ideals F R) (g := fun ψ => ψ.𝔪) fun ψ m => mem_ideals.2 ⟨ψ.ne_bot, (G ψ m).2.2⟩]
  refine sum_le_sum fun 𝔠 m => ?_
  have o := (ratio_bounds m).1
  have := log_nonneg o
  have := totient_pos (mem_ideals.1 m).1
  calc _ = ratio 𝔠 * (log (ratio 𝔠) * ∑ ψ ∈ s with ψ.𝔪 = 𝔠, ∫ t, (archSize ψ t ^ 2)⁻¹) := by
        rw [mul_sum, mul_sum]; exact sum_congr rfl fun ψ m => by rw [integral_const_mul, (mem_filter.1 m).2]
    _ ≤ _ := by
        grw [h 𝔠 {ψ ∈ s | ψ.𝔪 = 𝔠} fun ψ m => (mem_filter.1 m).imp_left fun m => (G ψ m).2.1, l, ← (mem_ideals.1 m).2]
        generalize log (ratio 𝔠) = x
        unfold ratio; field_simp; rfl

end SteinbergRankThree.Analysis.Detect
