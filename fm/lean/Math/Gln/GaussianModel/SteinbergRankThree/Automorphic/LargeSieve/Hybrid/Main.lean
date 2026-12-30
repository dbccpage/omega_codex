import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.Hybrid.Boxes
import Gln.GaussianModel.SteinbergRankThree.Automorphic.LargeSieve.CharacterCount

noncomputable section

namespace SteinbergRankThree.Analysis.Sieve.Hybrid

open NumberField Finset MeasureTheory
open Units.dirichletUnitTheorem (w₀)
open scoped Classical

theorem cover {ι J : Type} [Countable J] {s : Finset ι} {g : ι → ℝ → ℝ} {B : ℝ} (f : J → ι → ℝ → ℝ) (int : ∀ j i, Integrable (f j i))
    (p : ∀ j i t, 0 ≤ f j i t) (le : ∀ i ∈ s, ∀ t, ∃ j, ‖g i t‖ ≤ f j i t) (h : ∀ u : Finset J, ∑ j ∈ u, ∑ i ∈ s, ∫ t, f j i t ≤ B) :
    ∑ i ∈ s, ∫ t, g i t ≤ B := by
  have q (j i) : 0 ≤ ∫ t, f j i t := integral_nonneg (p j i)
  refine (ENNReal.ofReal_le_ofReal_iff (h ∅)).1 (calc
    _ ≤ ∑ i ∈ s, ∫⁻ t, ∑' j, .ofReal (f j i t) := (Real.ofReal_le_enorm _).trans <| enorm_sum_le_of_le _ fun i m =>
      (enorm_integral_le_lintegral_enorm _).trans <| lintegral_mono fun t => (le i m t).elim fun j l =>
        le_trans (ofReal_norm (g i t) ▸ ENNReal.ofReal_le_ofReal l) (ENNReal.le_tsum j)
    _ = ∑' j, .ofReal (∑ i ∈ s, ∫ t, f j i t) := by
      simp only [ENNReal.ofReal_sum_of_nonneg fun i _ => q _ i, ofReal_integral_eq_lintegral_ofReal (int _ _) (.of_forall (p _ _))]
      rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
      exact sum_congr rfl fun i _ => lintegral_tsum fun j => (int j i).aemeasurable.ennreal_ofReal
    _ ≤ _ := ENNReal.summable.tsum_le_of_sum_le fun u => by
      rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => sum_nonneg fun i _ => q j i]; exact ENNReal.ofReal_le_ofReal (h u))

theorem sum_dyadic_le (κ : Type) [Fintype κ] {ε : ℝ} (p : 0 < ε) : ∃ C : ℝ, ∀ u : Finset (κ → ℕ), ∑ j ∈ u, ((∏ w, 2 ^ j w : ℝ) ^ ε)⁻¹ ≤ C := by
  obtain ⟨C, h⟩ := summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (Real.one_lt_rpow one_lt_two p))
  refine ⟨∏ _ : κ, C, fun u => (sum_le_sum_of_subset_of_nonneg (t := Fintype.piFinset fun w => u.image (· w))
    (fun j m => Fintype.mem_piFinset.2 fun w => mem_image_of_mem _ m) fun _ _ _ => by positivity).trans ?_⟩
  refine le_trans (b := ∏ w, ∑ n ∈ u.image (· w), ((2 : ℝ) ^ ε)⁻¹ ^ n) (le_of_eq ?_) ?_
  · rw [prod_univ_sum]
    congr! 1
    rw [← Real.finsetProd_rpow _ _ fun _ _ => by positivity]
    simp [Real.rpow_pow_comm]
  · gcongr; exact sum_le_hasSum _ (fun _ _ => by positivity) h

variable {F : Type} [Field F] [NumberField F]

theorem one_le_div_totient {𝔮 : Ideal (𝓞 F)} (h : 𝔮 ≠ ⊥) : (1 : ℝ) ≤ 𝔮.absNorm / totient 𝔮 :=
  have := Ideal.finiteQuotientOfFreeOfNeBot _ h
  (one_le_div (totient_pos h)).2 (Nat.cast_le.2 (Nat.card_le_card_of_injective (β := 𝓞 F ⧸ 𝔮) _ Units.val_injective))

variable [IsTotallyReal F]

variable (F) in
theorem dyadic {ε : ℝ} (p : 0 < ε) : ∃ C : ℝ, ∀ s : Finset (Hecke F), (∀ ψ ∈ s, ψ.Primitive ∧ Normal ψ) → ∀ Z ≥ 0, ∀ B ≥ 0,
    ∀ (c) (g : Hecke F → ℝ → ℝ) (Q ρ : ℝ → ℝ), (∀ P ≥ 1, 1 ≤ Q P ∧ 0 ≤ ρ P ∧ ρ P * (Z + Q P ^ 2 * P) ≤ B / P ^ ε) →
      (∀ ψ ∈ s, ∀ t, ∀ P ≥ 1, P ≤ archSize ψ t → g ψ t ≠ 0 →
        ψ.𝔪.absNorm ≤ Q P ∧ ‖g ψ t‖ ≤ ρ P * (ψ.𝔪.absNorm / totient ψ.𝔪 * ‖poly Z c ψ t‖ ^ 2)) → ∑ ψ ∈ s, ∫ t, g ψ t ≤ C * B * mass Z c := by
  obtain ⟨C, box⟩ := boxes (count_zero F)
  obtain ⟨D, sum⟩ := sum_dyadic_le (InfinitePlace F) p
  let E : ℝ := 2 ^ Fintype.card (InfinitePlace F)
  refine ⟨|C| * E * D, fun s good Z z B b c g Q ρ h le => ?_⟩
  let P (j : InfinitePlace F → ℕ) : ℝ := ∏ w, 2 ^ j w
  have one (j) : 1 ≤ P j := one_le_prod₀ fun _ _ => one_le_pow₀ one_le_two
  have pos : 0 ≤ mass Z c := by unfold mass; positivity
  choose q r h using fun j => h _ (one j)
  let f j (ψ : Hecke F) := if ψ.𝔪.absNorm ≤ Q (P j) then
    {t | ∀ w, |t - ψ.t w| ≤ 2 * 2 ^ j w}.indicator fun t => ρ (P j) * (ψ.𝔪.absNorm / totient ψ.𝔪 * ‖poly Z c ψ t‖ ^ 2) else 0
  have nonneg (j ψ t) : 0 ≤ f j ψ t := by have := r j; simp only [f, ite_apply, Set.indicator, Pi.zero_apply]; positivity
  refine cover f (fun j ψ => ?_) nonneg (fun ψ m t => ?_) fun u => (sum_le_sum (g := fun j => |C| * E * B * mass Z c * (P j ^ ε)⁻¹) fun j _ => ?_).trans ?_
  · unfold f; split; swap; exact integrable_zero ..
    exact (ContinuousOn.integrableOn_compact (isCompact_box ψ _) (by fun_prop)).integrable_indicator (isCompact_box ψ _).measurableSet
  · by_cases n : g ψ t = 0
    · exact ⟨0, by simpa [n] using nonneg ..⟩
    choose j lo up using fun w => exists_nat_pow_near (x := 2 + |t - ψ.t w|) (by linarith [abs_nonneg (t - ψ.t w)]) one_lt_two
    specialize le ψ m t _ (one j) (by rw [archSize_eq]; unfold P; gcongr with w; exact lo w) n
    refine ⟨j, le.2.trans (le_of_eq ?_)⟩
    simp only [f, ite_eq_left le.1]
    rw [Set.indicator_of_mem]
    exact fun w => by linarith [up w, pow_succ (2 : ℝ) (j w)]
  · have := box _ (q j) {ψ ∈ s | ψ.𝔪.absNorm ≤ Q (P j)} (by simp +contextual [good]) (fun w => 2 * 2 ^ j w)
      (fun w => pow_succ' (2 : ℝ) _ ▸ one_le_pow₀ one_le_two) Z z c
    replace := this.trans (c := |C| * (E * (Z + Q (P j) ^ 2 * P j)) * mass Z c) <| by
      rw [prod_mul_distrib, prod_const, card_univ]
      gcongr ?_ * ?_ * _
      exacts [le_abs_self C, by linarith [le_mul_of_one_le_left z (one_le_pow₀ one_le_two : 1 ≤ E)]]
    refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left this (r j)).trans ?_)
    · rw [mul_sum, sum_filter]
      congr! 1 with ψ
      unfold f; split; swap; simp
      rw [integral_indicator (isCompact_box ψ _).measurableSet, integral_const_mul, integral_const_mul]
    · convert mul_le_mul_of_nonneg_left (h j) (by positivity : 0 ≤ |C| * E * mass Z c) using 1 <;> ring
  · grw [← mul_sum, sum u]; linarith

variable (F) in
theorem finite (Q B : ℝ) : {ψ : Hecke F | Normal ψ ∧ ψ.𝔪.absNorm ≤ Q ∧ ∀ w, |ψ.t w| ≤ B}.Finite := by
  obtain ⟨C, h⟩ := count_zero F
  suffices ∀ 𝔮, {ψ : Hecke F | (Normal ψ ∧ ψ.𝔪 = 𝔮) ∧ ∀ w, |ψ.t w| ≤ B}.Finite from
    ((ideals F Q).finite_toSet.biUnion fun 𝔮 _ => this 𝔮).subset fun ψ m =>
      Set.mem_biUnion (mem_coe.2 (mem_ideals.2 ⟨ψ.ne_bot, m.2.1⟩)) ⟨⟨m.1, rfl⟩, m.2.2⟩
  refine fun 𝔮 => Set.not_infinite.1 fun i => ?_
  obtain ⟨φ, -, m⟩ := i.nonempty
  have := (abs_nonneg _).trans (m w₀)
  obtain ⟨n, lt⟩ := exists_lt_nsmul (a := ((∏ _ : InfinitePlace F, (2 + B)) ^ 2)⁻¹) (by positivity) (C * totient 𝔮)
  obtain ⟨s, sub, rfl⟩ := i.exists_subset_card_eq n
  refine lt.not_ge ((card_nsmul_le_sum _ _ _ fun ψ m => ?_).trans (h 𝔮 s fun ψ m => (sub m).1))
  rw [archSize_eq]
  gcongr ((∏ w, (2 + ?_)) ^ 2)⁻¹ with w
  simpa using (sub m).2 w

theorem mem_below {Y : ℝ} {ψ : Hecke F} : ψ ∈ below F Y ↔ ψ.Primitive ∧ Normal ψ ∧ ∃ t, condAt ψ t ≤ Y := by
  rw [below, dite_eq_left ((finite F Y (2 * Y)).subset ?_)]; simp
  rintro ψ ⟨-, n, t, h⟩
  have le (w) : 2 + |t - ψ.t w| ≤ Y := by
    grw [← h, condAt, ← le_mul_of_one_le_left (archSize_pos ψ t).le (Automorphic.one_le_absNorm ψ.ne_bot), archSize_eq, ← mul_prod_erase _ _ (mem_univ w)]
    exact le_mul_of_one_le_right (by positivity) (one_le_prod₀ fun w _ => by linarith [abs_nonneg (t - ψ.t w)])
  refine ⟨n, (le_mul_of_one_le_right (by positivity) (one_le_archSize ψ t)).trans h, fun w => ?_⟩
  have := le w; have := le w₀; have := n.first
  grind

instance : HasHybrid F where
  boxes := boxes (count_zero F)
  pointwise := pointwise (count_zero F)
  mem_below := mem_below
  count := count F
  count_zero := count_zero F
  weighted := (dyadic F one_pos).imp fun C h Q q s good Z z c => by
    simp only [← integral_const_mul]
    refine h s (fun ψ m => (good ψ m).imp_right (·.1)) Z z _ (by positivity) c _ (fun _ => Q) (fun P => (P ^ 2)⁻¹) (fun P p => ⟨q, by positivity, ?_⟩)
      fun ψ m t P p le _ => ⟨(good ψ m).2.2, ?_⟩
    · rw [Real.rpow_one]; field_simp; nlinarith
    · rw [Real.norm_of_nonneg (by positivity), inv_mul_eq_div, mul_div_assoc]; gcongr
  total_le ε e := (dyadic F e).imp fun C h Y y Z z c => by
    rw [total, sum_congr rfl fun ψ _ => (integral_indicator (measurableSet_le (by unfold condAt; fun_prop) measurable_const)).symm, mul_assoc C]
    refine h _ (fun ψ m => (mem_below.1 m).imp_right (·.1)) Z z _ (by positivity) c _ (fun P => max 1 (Y / P)) (fun P => if P ≤ Y then 1 else 0)
      (fun P p => ⟨le_max_left .., by positivity, ?_⟩) fun ψ m t P p le n => ?_
    · split_ifs with l; swap; rw [zero_mul]; positivity
      rw [max_eq_right ((one_le_div (by positivity)).2 l), mul_div_right_comm]
      gcongr ?_ * (_ + ?_)
      · rw [one_le_div (by positivity)]; gcongr
      · field_simp; exact p
    have k := Set.mem_of_indicator_ne_zero n
    have l : ψ.𝔪.absNorm * P ≤ Y := by grw [le]; exact k
    refine ⟨le_max_of_le_right ((le_div_iff₀ (by positivity)).2 l), ?_⟩
    rw [ite_eq_left (by nlinarith [Automorphic.one_le_absNorm ψ.ne_bot]), Set.indicator_of_mem k, one_mul, norm_pow, norm_norm]
    exact le_mul_of_one_le_left (by positivity) (one_le_div_totient ψ.ne_bot)

instance : HasSieve F where
  finite _ B Q := (finite F Q B).subset fun _ h => ⟨⟨h.first, by simp [h.even]⟩, h.le, h.frequency⟩
  sieve B := by
    obtain ⟨C, N, h⟩ := pointwise (count_zero F)
    refine ⟨(∏ _ : InfinitePlace F, (2 + |B|)) ^ N * C, fun S Q q c t => ?_⟩
    specialize h Q q (chars S B Q) (fun ψ m => have h := inFamily_of_mem m; ⟨h.primitive, ⟨h.first, by simp [h.even]⟩, h.le⟩) c t
    rw [mul_assoc _ C, mul_assoc, ← div_le_iff₀' (by positivity), sum_div]
    refine (sum_le_sum fun ψ m => ?_).trans h
    rw [archSize_eq]
    refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_div_totient ψ.ne_bot))
    gcongr _ / (∏ w, (_ + ?_)) ^ _ with w
    simpa using ((inFamily_of_mem m).frequency w).trans (le_abs_self B)

end SteinbergRankThree.Analysis.Sieve.Hybrid
