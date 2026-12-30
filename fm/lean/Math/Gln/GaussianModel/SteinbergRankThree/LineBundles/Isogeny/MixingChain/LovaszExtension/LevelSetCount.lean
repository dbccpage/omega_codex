import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.Rounding
import Mathlib.Analysis.PSeries
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds.Questions
open MeasureTheory Finset Filter
open scoped BigOperators

theorem exists_sample {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSingletonClass X] {μ : Measure Ω} {ρ : Ω → ℝ} {S : Ω → X}
    (m : Measurable S) (i : Integrable ρ μ) (pos : ∀ z, 0 ≤ ρ z) (l : ∫ z, ρ z ∂μ ≤ 4) {F : Finset X} (n : F.Nonempty) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Q : I → X), Fintype.card I ≤ 5 * #F ∧ ∀ d : X → ℝ, (∀ x, 0 ≤ d x) →
      Integrable (fun z => Set.indicator F d (S z) * ρ z) μ ∧ ∫ z, Set.indicator F d (S z) * ρ z ∂μ ≤ 5 * 𝔼 i, d (Q i) := by
  classical
  let p x := ∫ z, (S ⁻¹' {x}).indicator ρ z ∂μ
  have e (d : X → ℝ) : Integrable (fun z => Set.indicator F d (S z) * ρ z) μ ∧ ∫ z, Set.indicator F d (S z) * ρ z ∂μ = ∑ x : F, d x * p x := by
    have e z : Set.indicator F d (S z) * ρ z = ∑ x ∈ F, d x * (S ⁻¹' {x}).indicator ρ z := by simp [Set.indicator_apply]
    have j x (_ : x ∈ F) := (i.indicator (m (.singleton x))).const_mul (d x)
    simp only [e, integral_finsetSum _ j, integral_const_mul]; exact ⟨integrable_finsetSum _ j, (sum_coe_sort F _).symm⟩
  have total : ∑ x : F, p x ≤ 4 := by
    simpa using (e 1).2.ge.trans ((integral_mono (e 1).1 i fun z => mul_le_of_le_one_left (pos z) (Set.indicator_le_self' (by simp) _)).trans l)
  let I := Σ x : F, Fin (⌊p x * #F⌋₊ + 1)
  have : Nonempty I := n.elim fun x h => ⟨⟨x, h⟩, 0⟩
  have size : (Fintype.card I : ℝ) ≤ 5 * #F := by
    simp only [I, Fintype.card_sigma, Fintype.card_fin]; push_cast
    grw [sum_le_sum fun (x : F) _ => add_le_add_left (Nat.floor_le (mul_nonneg (a := p x)
      (integral_nonneg (Set.indicator_nonneg fun z _ => pos z)) (#F).cast_nonneg)) 1, sum_add_distrib, ← sum_mul, total]
    simp; linarith
  refine ⟨I, inferInstance, this, (·.1), mod_cast size, fun d h => ⟨(e d).1, ?_⟩⟩
  have : 0 ≤ ∑ i : I, d i.1 := sum_nonneg fun _ _ => h _
  rw [(e d).2, Fintype.expect_eq_sum_div_card]; grw [size]
  rw [← mul_div_assoc, mul_div_mul_left _ _ (by simp), le_div_iff₀ (by simpa), sum_mul, Fintype.sum_sigma]; gcongr with x
  simp only [sum_const, card_fin, nsmul_eq_mul]; push_cast; nlinarith [Nat.lt_floor_add_one (p x * #F), h x]

theorem card_light : ∀ᶠ N : ℕ in atTop, ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (s : Finset ℤ) (X : ℕ),
    #{n ∈ Fintype.piFinset fun _ : ν => s | ∏ k, (1 + n k ^ 2) ≤ (X : ℤ)} ≤ X * N ^ Fintype.card ν := by
  have u : Summable fun n : ℤ => (1 + n ^ 2 : ℝ)⁻¹ := (Real.summable_one_div_int_pow.2 one_lt_two).of_norm_bounded_eventually <|
    (eventually_cofinite_ne 0).mono fun n h => by rw [Real.norm_of_nonneg (by positivity), one_div]; gcongr; simp
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (∑' n : ℤ, (1 + n ^ 2 : ℝ)⁻¹)] with N h ν _ _ s X
  rw [← Nat.cast_le (α := ℝ), ← sum_boole]
  calc _ ≤ ∑ n ∈ Fintype.piFinset fun _ : ν => s, X * ∏ k, (1 + n k ^ 2 : ℝ)⁻¹ := sum_le_sum fun n _ => by
        split_ifs with l; swap; positivity
        rw [prod_inv_distrib, le_mul_inv_iff₀ (by positivity), one_mul]; exact mod_cast l
    _ ≤ _ := by
      rw [← mul_sum, ← prod_univ_sum _ fun _ (n : ℤ) => (1 + n ^ 2 : ℝ)⁻¹, prod_const, card_univ]; push_cast; gcongr
      exact (u.sum_le_tsum _ fun _ _ => by positivity).trans h

theorem exists_levels : ∀ᶠ N : ℕ in atTop, ∀ {A : Type} {b : ℕ} {ω : A → Matrix (Fin b) (Fin b) ℤ}, IsCode ω → 0 < b →
    ∃ F : Finset (Set A), 5 * #F ≤ (N ^ b) ^ 23 ∧ ∀ s : _ → ℝ, ∏ k, (1 + s k ^ 2) / 4 ≤ 1 → ∀ t, {a | t ≤ rounded ω N s a} ∈ F := by
  filter_upwards [card_light, eventually_ge_atTop 20] with N light big A b ω code o
  classical
  let X := (N ^ b) ^ 6; let M : ℕ := b * (b * (X * X))
  let G := {n ∈ Fintype.piFinset fun _ : Fin b ⊕ Fin b => Icc (-X : ℤ) X | ∏ k, (1 + n k ^ 2) ≤ (X : ℤ)}
  let B (n : Fin b ⊕ Fin b → ℤ) a := ∑ i, ∑ j, n (.inl i) * ω a i j * n (.inr j)
  refine ⟨image₂ (fun n t => {a | t ≤ B n a}) G (Icc (-M : ℤ) (M + 1)), ?_, fun s good t => ?_⟩
  · have u : b ≤ N ^ b := (Nat.lt_pow_self (by omega)).le
    have v : 20 ≤ N ^ b := big.trans (Nat.le_self_pow o.ne' N)
    have : 0 < M := by positivity
    have : #(Icc (-M : ℤ) (M + 1)) ≤ 4 * M := by rw [Int.card_Icc]; omega
    grw [card_image₂_le, this, light]
    calc _ = 20 * b ^ 2 * (N ^ b) ^ 20 := by simp only [M, X, Fintype.card_sum, Fintype.card_fin]; ring
      _ ≤ N ^ b * (N ^ b) ^ 2 * (N ^ b) ^ 20 := by gcongr
      _ = _ := by ring
  let n k := away (N * s k)
  rify at big
  have weight : ∏ k, (1 + n k ^ 2) ≤ (X : ℤ) := by
    rify
    calc _ ≤ ∏ k, N ^ 3 * ((1 + s k ^ 2) / 4) := by
          gcongr ∏ k, ?_ with k; rw [← sq_abs, pow_succ _ 2]; grw [(away_spec _).2.2]; nth_grw 3 [← big]
          nlinarith [sq_nonneg (1 - |N * s k|), sq_abs (N * s k), sq_nonneg (N * s k)]
      _ ≤ _ := by rw [prod_mul_distrib]; grw [good]; simp [X]; exact le_of_eq (by ring)
  have size k : |n k| ≤ X := by
    refine le_trans ?_ ((Int.le_of_dvd (by positivity) (dvd_prod_of_mem _ (mem_univ k))).trans weight); nlinarith [sq_abs (n k)]
  have range a : |B n a| ≤ M := by
    have (i j : Fin b) : |n (.inl i) * ω a i j * n (.inr j)| ≤ X * 1 * X := by
      rw [abs_mul, abs_mul]; gcongr; exacts [size _, (sq_le_one_iff_abs_le_one _).1 (code.sq ..).le, size _]
    simp only [B]; grw [abs_sum_le_sum_abs, abs_sum_le_sum_abs, this]; simp [M]
  refine mem_image₂.2 ⟨n, mem_filter.2 ⟨by simp [← abs_le, size], weight⟩, max (-M) (min (M + 1) ⌈t * (N ^ 2 * b)⌉), by simp; omega, Set.ext fun a => ?_⟩
  have : rounded ω N s a = B n a / (N ^ 2 * b) := by
    simp only [rounded, charge, B, Int.cast_sum, Int.cast_mul, sum_div]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  show _ ≤ B n a ↔ t ≤ rounded ω N s a
  rw [this, le_div_iff₀ (by positivity), ← Int.ceil_le]; have := abs_le.1 (range a); omega
