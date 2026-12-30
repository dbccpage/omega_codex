import Gln.GaussianModel.Foundations.Theta.Marks.Weyl
import Gln.GaussianModel.Foundations.Motives.Readings.Values.TypicalRegisters

noncomputable section
namespace Maass.Legs.Patterns
open GaussianFoundations.Motives.Readings.Values Filter Topology Finset MeasureTheory
open scoped Classical BigOperators

section
variable {Ω α β : Type} [Fintype Ω] [Nonempty Ω] [Fintype α] [Fintype β] {δ : ℝ}

theorem uniform_of_dvd (d : Nat.card α ∣ Nat.card Ω) : ∃ f : Ω → α, Uniform f := by
  obtain ⟨k, h⟩ := d
  have : NeZero k := ⟨right_ne_zero_of_mul (h ▸ Nat.card_pos.ne')⟩
  obtain ⟨e⟩ := (Finite.card_eq (α := Ω) (β := α × Fin k)).1 (by rw [h]; simp)
  exact ⟨_, Uniform.fst.comp (.equiv e)⟩

theorem exists_near_uniform (d : Nat.card α ∣ Nat.card Ω) (p : 0 ≤ δ) {f : Ω → α} (h : ∀ a, pr (f · = a) ≤ (1 + δ) * (Nat.card α : ℝ)⁻¹) :
    ∃ g, Uniform g ∧ pr (fun x => f x ≠ g x) ≤ δ := by
  obtain ⟨g, u⟩ := uniform_of_dvd d
  obtain ⟨e, c⟩ := exists_coupling rfl f g
  have v := u.comp (.equiv e)
  have : Nonempty α := .map f ‹_›
  refine ⟨_, v, (sum_prob_fiber f _).ge.trans ((sum_le_card_nsmul _ _ (δ * (Nat.card α : ℝ)⁻¹) fun a _ => ?_).trans_eq (by simp; field_simp))⟩
  rcases le_total (pr (f · = a)) (pr (g · = a)) with l | l
  · exact (prob_mono₈ (q := fun _ => False) fun x k => k.1 (k.2.trans ((c a x).1 l k.2).symm)).trans (by rw [prob_false₂]; positivity)
  · have s := prob_and_add_prob_and_not (f · = a) fun x => g (e x) = a
    rw [prob_congr₈ fun x => and_iff_right_of_imp ((c a x).2 l), v.fibre, prob_congr₈ (q := fun x => f x ≠ g (e x) ∧ f x = a) (by grind)] at s
    linarith [h a]

theorem exists_sorting (d : Nat.card β ∣ Nat.card Ω) (p : 0 < δ) (f : Ω → α) (l : Nat.card α ≤ δ ^ 2 * Nat.card β) :
    ∃ (Q : Ω → β) (ψ : β → α), Uniform Q ∧ pr (fun x => f x ≠ ψ (Q x)) ≤ δ + δ := by
  obtain ⟨g, u⟩ := uniform_of_dvd d
  have : Nonempty α := .map f ‹_›
  have : Nonempty β := .map g ‹_›
  have a := Nat.card_pos (α := α); have b := Nat.card_pos (α := β)
  obtain ⟨Q, ψ, v, h⟩ := exists_above f u (η := δ / Nat.card α) (by positivity)
  refine ⟨Q, ψ, v, h.trans (add_le_add ((sum_prob_fiber f _).ge.trans ((sum_le_card_nsmul _ _ (δ / Nat.card α) fun a _ => ?_).trans_eq
    (by simp; field_simp))) (by field_simp; linarith))⟩
  by_cases k : pr (f · = a) < δ / Nat.card α
  · exact (prob_mono₈ fun _ => And.right).trans k.le
  · exact (prob_mono₈ (q := fun _ => False) fun x (h : pr (f · = f x) < _ ∧ f x = a) => k (h.2 ▸ h.1)).trans (by rw [prob_false₂]; positivity)

end

theorem ae_irrational {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
    [(volume : Measure E).IsAddHaarMeasure] (f : E →ₗ[ℝ] ℝ) (x) (n : f x ≠ 0) : ∀ᵐ x, Irrational (f x) :=
  (ae_comp_linearMap_mem_iff f volume volume (f.surjective fun e => n (by simp [e])) (Set.countable_range _).measurableSet.compl).2
    ((Set.countable_range _).ae_notMem _)

variable (n m : ℕ)

abbrev Sample := ZMod (2 ^ n) × Fin (2 ^ m)

def reading (u : ℝ) (x : Sample n m) : ZMod (2 ^ n) := x.1 + round (2 ^ n * (x.2.1 * u))

theorem card_sample : Nat.card (Sample n m) = 2 ^ (n + m) := by simp [pow_add]

theorem uniform_digitReading (u) : Uniform (reading n m u) :=
  Uniform.fst.comp (.equiv (.prodCongrLeft fun l : Fin (2 ^ m) => .addRight (round (2 ^ n * (l.1 * u)) : ZMod (2 ^ n))))

@[fun_prop] theorem measurable_digitReading : Measurable (reading n m) := by
  refine Measurable.of_eval fun x => (measurable_of_countable fun k : ℤ => x.1 + k).comp ?_
  simp only [round_eq]; fun_prop

theorem eventually_digitReading_eq_of_irrational {u} (h : Irrational u) : ∀ᶠ v in 𝓝 u, reading n m v = reading n m u := by
  simp only [funext_iff, eventually_all, reading, round_eq]
  intro x
  by_cases z : x.2.1 = 0
  · simp [z]
  have i : Irrational (2 ^ n * (x.2.1 * u) + 1 / 2) := by
    convert ((h.natCast_mul z).natCast_mul (NeZero.ne (2 ^ n))).add_ratCast (1 / 2) <;> push_cast <;> rfl
  have c : Continuous fun v : ℝ => 2 ^ n * (x.2.1 * v) + 1 / 2 := by fun_prop
  filter_upwards [c.tendsto u (Ico_mem_nhds ((Int.floor_le _).lt_of_ne' (i.ne_int _)) (Int.lt_floor_add_one _))] with v k
  rw [Int.floor_eq_on_Ico _ _ k]

theorem tendsto_expect_pow {z : ℂ} (o : ‖z‖ = 1) (n : z ≠ 1) : Tendsto (fun m => 𝔼 l : Fin m, z ^ l.1) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun m => ?_) (tendsto_const_div_atTop_nhds_zero_nat ((1 + 1) / ‖z - 1‖))
  rw [expect_eq_sum_div_card, ← sum_range, geom_sum_eq n]; simp; gcongr; simpa [o] using norm_sub_le (z ^ m) 1

open GaussianFoundations.Theta.Marks (eventually_cell digit_coe) in
theorem eventually_indep {j} {u : Fin j → ℝ} (h : ∀ k : _ → ℤ, k ≠ 0 → Irrational (∑ i, k i * u i)) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ m in atTop, ∃ g, Uniform g ∧ pr (fun x => (fun i => reading n m (u i) x) ≠ g x) ≤ δ := by
  have cell a := eventually_cell (2 ^ n) (l := atTop) (φ := fun m (l : Fin (2 ^ m)) i => (l.1 * u i : ℝ)) (fun k z => by
    refine ((tendsto_expect_pow (z := AddCircle.toCircle (T := 1) (∑ i, k i * u i : ℝ)) (by simp) fun e => ?_).comp
      (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).congr fun m => expect_congr rfl fun l _ => ?_
    · obtain ⟨r, e⟩ := (AddCircle.coe_eq_zero_iff _).1 (AddCircle.injective_toCircle one_ne_zero ((Circle.coe_eq_one.1 e).trans AddCircle.toCircle_zero.symm))
      exact (h k z).ne_int r (by simp [← e])
    · simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, ← fourier_one, fourier_coe_apply, ← Complex.exp_sum, ← Complex.exp_nat_mul]
      simp only [Complex.ofReal_sum, mul_sum, sum_div]; congr! 2; push_cast; ring) a
    (lt_mul_of_one_lt_left (by positivity) (lt_add_of_pos_right 1 p))
  filter_upwards [eventually_all.2 cell, eventually_ge_atTop (n * j)] with m cell l
  refine exists_near_uniform (by rw [card_sample]; simpa [← pow_mul] using pow_dvd_pow 2 (le_add_left l)) p.le fun a => ?_
  rw [fubini_pr_prod_eq_expect_pr]
  refine expect_le univ_nonempty fun φ _ => ?_
  rw [pr, div_le_iff₀ (by simp)]; simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  convert cell (fun i => a i - φ) using 4
  · simp only [funext_iff, digit_coe, reading, eq_sub_iff_add_eq']; simp
  · congr!

theorem exists_list (R : ℕ) : ∃ (C : Type) (_ : Fintype C), ∀ n m (a b c : ℝ), ∃ f : Sample n m → (Fin 3 → ZMod (2 ^ n)) × C, ∀ i j : ℤ,
    |i| ≤ R → |j| ≤ R → ∃ ψ : _ → _, ∀ x, reading n m (a + i * b + j * c) x = ψ (f x) := by
  have carry (a b c : ℝ) (i j : Icc (-R : ℤ) R) :
      round (a + i.1 * b + j.1 * c) - (round a + i.1 * round b + j.1 * round c) ∈ Icc (-(R + 1) : ℤ) (R + 1) := by
    have l (i : Icc (-R : ℤ) R) (b : ℝ) : |i.1 * (b - round b)| ≤ R * (1 / 2) := by
      grw [abs_mul, abs_sub_round]; gcongr; exact_mod_cast abs_le.2 (mem_Icc.1 i.2)
    have := abs_le.1 (l i b); have := abs_le.1 (l j c); have := abs_le.1 (abs_sub_round a)
    have := abs_le.1 (abs_sub_round (a + i.1 * b + j.1 * c))
    rw [mem_Icc]; rify; constructor <;> linarith
  refine ⟨Icc (-R : ℤ) R → Icc (-R : ℤ) R → Icc (-(R + 1) : ℤ) (R + 1), inferInstance, fun n m a b c => ⟨fun x =>
    let t (u : ℝ) := 2 ^ n * (x.2.1 * u)
    (![x.1 + round (t a), round (t b), round (t c)], fun i j => ⟨_, carry (t a) (t b) (t c) i j⟩), fun i j hi hj =>
    ⟨fun p => p.1 0 + i * p.1 1 + j * p.1 2 + (p.2 ⟨i, mem_Icc.2 (abs_le.1 hi)⟩ ⟨j, mem_Icc.2 (abs_le.1 hj)⟩).1, fun x => ?_⟩⟩⟩
  simp [reading]; ring_nf

theorem eventually_factor (R : ℕ) {δ : ℝ} (p : 0 < δ) : ∀ᶠ n in atTop, ∀ m ≥ 3 * n, ∀ a b c : ℝ, ∃ Q : Sample n m → Fin (2 ^ (4 * n)), Uniform Q ∧
    ∀ i j : ℤ, |i| ≤ R → |j| ≤ R → ∃ ψ, Uniform ψ ∧ pr (fun x => reading n m (a + i * b + j * c) x ≠ ψ (Q x)) ≤ δ := by
  obtain ⟨C, _, h⟩ := exists_list R
  filter_upwards [((tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).const_mul_atTop (r := (δ / 4) ^ 2) (by positivity)).eventually_ge_atTop
    (Nat.card C)] with n big m l a b c
  obtain ⟨f, h⟩ := h n m a b c
  obtain ⟨Q, φ, u, small⟩ := exists_sorting (β := Fin (2 ^ (4 * n))) (δ := δ / 4) (by rw [card_sample, Nat.card_fin]; exact pow_dvd_pow 2 (by lia))
    (by positivity) f (by grw [Nat.card_prod, Nat.cast_mul, big]; simp; ring_nf; rfl)
  refine ⟨Q, u, fun i j hi hj => ?_⟩
  obtain ⟨χ, e⟩ := h i j hi hj
  obtain ⟨g, v⟩ := uniform_of_dvd (Ω := Fin (2 ^ (4 * n))) (α := ZMod (2 ^ n)) (by simpa using pow_dvd_pow 2 (by lia : n ≤ 4 * n))
  obtain ⟨ψ, w, k⟩ := exists_uniform (uniform_digitReading n m (a + i * b + j * c)) u v fun y => χ (φ y)
  exact ⟨ψ, w, by grw [k, prob_mono₈ (q := fun x => f x ≠ φ (Q x)) fun x n k => n (by rw [e, k]), small]; linarith⟩

end Maass.Legs.Patterns
