import Gln.GaussianModel.MaassForms.TwoLegs.Patterns.DigitReading

noncomputable section
namespace SteinbergRankThree.Line.Patterns
open GaussianFoundations.Motives.Readings.Values Filter Topology Finset
open Maass.Legs.Patterns hiding exists_list eventually_factor

theorem exists_list (r R : ℕ) : ∃ (C : Type) (_ : Fintype C), ∀ n m (a : ℝ) (b : Fin r → ℝ), ∃ f : Sample n m → (ZMod (2 ^ n) × (Fin r → ZMod (2 ^ n))) × C,
    ∀ k : Fin r → ℤ, (∀ i, |k i| ≤ R) → ∃ ψ : _ → _, ∀ x, reading n m (a + ∑ i, k i * b i) x = ψ (f x) := by
  have carry (a : ℝ) (b : Fin r → ℝ) (k : Fin r → Icc (-R : ℤ) R) :
      round (a + ∑ i, (k i).1 * b i) - (round a + ∑ i, (k i).1 * round (b i)) ∈ Icc (-(r * R + 1) : ℤ) (r * R + 1) := by
    have l i : |(k i).1 * (b i - round (b i))| ≤ R * 1 := by
      grw [abs_mul, abs_sub_round]; gcongr; exacts [mod_cast abs_le.2 (mem_Icc.1 (k i).2), by norm_num]
    have := abs_le.1 ((abs_sum_le_sum_abs _ univ).trans (sum_le_card_nsmul _ _ _ fun i _ => l i))
    simp only [mul_sub, sum_sub_distrib, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have := abs_le.1 (abs_sub_round a); have := abs_le.1 (abs_sub_round (a + ∑ i, (k i).1 * b i))
    rw [mem_Icc]; rify; constructor <;> linarith
  refine ⟨(Fin r → Icc (-R : ℤ) R) → Icc (-(r * R + 1) : ℤ) (r * R + 1), inferInstance, fun n m a b => ⟨fun x =>
    let t (u : ℝ) := 2 ^ n * (x.2.1 * u)
    ((x.1 + round (t a), fun i => round (t (b i))), fun k => ⟨_, carry (t a) (fun i => t (b i)) k⟩), fun k h =>
    ⟨fun p => p.1.1 + ∑ i, k i * p.1.2 i + (p.2 fun i => ⟨k i, mem_Icc.2 (abs_le.1 (h i))⟩).1, fun x => ?_⟩⟩⟩
  have : (2 : ℝ) ^ n * (x.2.1 * (a + ∑ i, k i * b i)) = 2 ^ n * (x.2.1 * a) + ∑ i, k i * (2 ^ n * (x.2.1 * b i)) := by
    simp only [mul_add, mul_sum]; congr! 2; ring
  simp only [reading, this]; push_cast; ring

theorem eventually_factor (r R : ℕ) {δ : ℝ} (p : 0 < δ) : ∀ᶠ n in atTop, ∀ m ≥ (r + 2) * n, ∀ (a : ℝ) (b : Fin r → ℝ),
    ∃ Q : Sample n m → Fin (2 ^ ((r + 2) * n)), Uniform Q ∧
      ∀ k : Fin r → ℤ, (∀ i, |k i| ≤ R) → ∃ ψ, Uniform ψ ∧ pr (fun x => reading n m (a + ∑ i, k i * b i) x ≠ ψ (Q x)) ≤ δ := by
  obtain ⟨C, _, h⟩ := exists_list r R
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_mul_atTop (r := (δ / 4) ^ 2) (by positivity)).eventually_ge_atTop
    (Nat.card C)] with n big m l a b
  obtain ⟨f, h⟩ := h n m a b
  obtain ⟨Q, φ, u, small⟩ := exists_sorting (β := Fin (2 ^ ((r + 2) * n))) (δ := δ / 4) (by rw [card_sample, Nat.card_fin]; exact pow_dvd_pow 2 (le_add_left l))
    (by positivity) f (by grw [Nat.card_prod, Nat.cast_mul, big]; simp; ring_nf; rfl)
  refine ⟨Q, u, fun k hk => ?_⟩
  obtain ⟨χ, e⟩ := h k hk
  obtain ⟨g, v⟩ := uniform_of_dvd (Ω := Fin (2 ^ ((r + 2) * n))) (α := ZMod (2 ^ n)) (by simpa using pow_dvd_pow 2 (Nat.le_mul_of_pos_left n (r + 1).succ_pos))
  obtain ⟨ψ, w, k⟩ := exists_uniform (uniform_digitReading n m (a + ∑ i, k i * b i)) u v fun y => χ (φ y)
  exact ⟨ψ, w, by grw [k, prob_mono₈ (q := fun x => f x ≠ φ (Q x)) fun x n k => n (by rw [e, k]), small]; linarith⟩

end SteinbergRankThree.Line.Patterns
