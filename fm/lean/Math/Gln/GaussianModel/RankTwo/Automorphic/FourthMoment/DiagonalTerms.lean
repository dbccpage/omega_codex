import Gln.GaussianModel.RankTwo.Automorphic.FourthMoment.DivisorSwitching

noncomputable section
namespace Automorphic.Fourth.Switch
open NumberField Finset Module Filter ComplexConjugate
open Family (box ball mem_box mem_ball)
open Real (exp log)
open scoped Classical
variable {F : Type} [Field F] [NumberField F] (a : Ideal (𝓞 F) → ℂ) (𝔞 : Ideal (𝓞 F)) (g : ℝ → ℂ) {𝔫 : Ideal (𝓞 F)} {ν : 𝓞 F} {c y : ℝ}

def diagonal (y : ℝ) : ℝ := exp y * ‖variance a 𝔞 g y ⊥‖

theorem zero_le_mass (x) : 0 ≤ mass a x := by unfold mass; positivity

theorem monotone_mass : Monotone (mass a) := fun _ _ h => sum_le_sum_of_subset_of_nonneg (ideals_mono (Real.exp_le_exp.2 h)) fun _ _ _ => by positivity

variable {a 𝔞 g}

theorem Confined.diagonal_eq (k : Confined a 𝔞 g c) (y) : diagonal a 𝔞 g y = ∑ ν ∈ box F c (y / finrank ℚ F), exp y * ‖packet a 𝔞 g y 0 ν‖ ^ 2 := by
  rw [diagonal, variance, pair_eq (k.zero y 0) (k.zero y 0), sum_product, ← mul_sum]
  congr 1
  refine (congrArg _ ?_).trans (Complex.norm_of_nonneg (by positivity))
  simp +contextual [sub_eq_zero, Complex.mul_conj']

theorem norm_packet_sq (n : ν ≠ 0) (e : 𝔞 * 𝔫 = .span {ν}) (y) :
    exp y * ‖packet a 𝔞 g y 0 ν‖ ^ 2 = (cone F (logs (pos ν) ν) * ‖g (pos ν - y)‖) ^ 2 * exp (log 𝔫.absNorm - y) * (‖a 𝔫‖ ^ 2 / 𝔫.absNorm) := by
  obtain ⟨u, v⟩ := GaussianFoundations.Statement.Hecke.ne_bot_of_mul e n
  have := absNorm_pos v
  simp only [packet, spread, ite_eq_right n, ← e, dilate_mul u, show plane 0 (logs y ν) = 1 by simp [plane], mul_one, norm_mul,
    Complex.norm_of_nonneg (Real.exp_nonneg _), Complex.norm_of_nonneg (cone F).nonneg]
  rw [Real.exp_sub, Real.exp_neg, Real.exp_log this]; field_simp

theorem pos_eq_add (n : ν ≠ 0) (e : 𝔞 * 𝔫 = .span {ν}) : pos ν = log 𝔞.absNorm + log 𝔫.absNorm := by
  obtain ⟨u, v⟩ := GaussianFoundations.Statement.Hecke.ne_bot_of_mul e n
  rw [pos, ← e, map_mul, Nat.cast_mul, Real.log_mul (absNorm_pos u).ne' (absNorm_pos v).ne']

variable (w : Weight a g)
include w

variable (𝔞) in
theorem diagonal_le : ∃ C ≥ 0, ∃ d : ℕ, ∀ y, diagonal a 𝔞 g y ≤ C * (mass a (y + d) - mass a (y - d)) := by
  obtain ⟨c, -, k⟩ := exists_confined a 𝔞 w.compact
  obtain ⟨G, le⟩ := w.continuous.bounded_above_of_compact_support w.compact
  obtain ⟨d, lt⟩ := exists_nat_gt (finrank ℚ F * c + log 𝔞.absNorm)
  refine ⟨G ^ 2 * exp d * #(ball F (exp (2 * c))), by positivity, d, fun y => ?_⟩
  choose! 𝔫 eq using fun ν (m : ν ∈ 𝔞) => Ideal.dvd_span_singleton.2 m
  have near (ν) (m : ν ∈ {ν ∈ box F c (y / finrank ℚ F) | ν ∈ 𝔞}) : ν ≠ 0 ∧ 𝔞 * 𝔫 ν = .span {ν} ∧ log (𝔫 ν).absNorm ∈ Set.Ioc (y - d) (y + d) := by
    obtain ⟨b, m⟩ := mem_filter.1 m
    have := abs_le.1 (abs_pos_sub b)
    refine ⟨(mem_box.1 b).1, (eq ν m).symm, ?_, ?_⟩ <;> linarith [pos_eq_add (mem_box.1 b).1 (eq ν m).symm, Real.log_natCast_nonneg 𝔞.absNorm]
  rw [k.diagonal_eq, ← sum_filter_of_ne (p := (· ∈ 𝔞)) fun ν _ h => (of_spread_ne_zero (a := a) fun z => h (by simp [packet, z])).2.1,
    mass, mass, ← sum_sdiff_eq_sub (ideals_mono (Real.exp_le_exp.2 (by linarith [d.cast_nonneg (α := ℝ)]))), mul_assoc]
  grw [← sum_fibres_le (s := {ν ∈ box F c (y / finrank ℚ F) | ν ∈ 𝔞}) 𝔫 (fun _ => by positivity), mul_sum]
  · refine sum_le_sum fun ν m => ?_
    obtain ⟨n, e, -, l⟩ := near ν m
    have := (cone F).nonneg (x := logs (pos ν) ν)
    grw [norm_packet_sq n e, (cone F).le_one, le, l]; simp
  · intro ν m
    obtain ⟨n, e, u, l⟩ := near ν m
    have z := (GaussianFoundations.Statement.Hecke.ne_bot_of_mul e n).2
    exact mem_sdiff.2 ⟨mem_ideals.2 ⟨z, Real.le_exp_of_log_le l⟩, fun m => u.not_ge ((Real.log_le_iff_le_exp (absNorm_pos z)).2 (mem_ideals.1 m).2)⟩
  · refine fun b => Nat.cast_le.2 ((card_le_card fun ν m => ?_).trans (card_generators c (y / finrank ℚ F) (𝔞 * b)))
    rw [mem_filter] at m; obtain ⟨m, rfl⟩ := m
    exact mem_filter.2 ⟨(mem_filter.1 m).1, eq ν (mem_filter.1 m).2⟩

variable (𝔞) in
theorem sum_diagonal_le : ∃ C ≥ 0, ∃ d : ℕ, ∀ K : ℕ, ∑ k ∈ range K, diagonal a 𝔞 g k ≤ C * mass a (K + d) := by
  obtain ⟨C, p, d, h⟩ := diagonal_le 𝔞 w
  refine ⟨C * (2 * d), by positivity, d, fun K => ?_⟩
  grw [sum_le_sum fun (k : ℕ) _ => h k, ← mul_sum, mul_assoc, sum_sub_distrib]
  gcongr
  have e := sum_range_add (fun k => mass a (k - d)) K (2 * d)
  have l := sum_le_card_nsmul (range (2 * d)) (fun k => mass a ((K + k : ℕ) - d)) (mass a (K + d)) fun k m =>
    monotone_mass a (sub_le_iff_le_add.2 (by norm_cast; grind))
  rw [add_comm K, sum_range_add] at e
  simp only [show ∀ k : ℕ, ((2 * d + k : ℕ) - d : ℝ) = k + d from fun k => by push_cast; ring] at e
  rw [card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_two] at l
  linarith [sum_nonneg (s := range (2 * d)) fun k _ => zero_le_mass a (k - d)]

theorem mass_le_diagonal : ∃ D, ∀ u v : ℕ, mass a (v - D - 1) ≤ mass a u + exp D * ∑ 𝔞 ∈ ideals F (exp D), ∑ k ∈ Ico u v, diagonal a 𝔞 g k := by
  obtain ⟨D, h⟩ := exists_cone F
  choose! 𝔞 mem ν n e one using h
  choose c _ k using fun 𝔞 => exists_confined a 𝔞 w.compact
  refine ⟨D, fun u v => (sum_inter_add_sum_sdiff _ (ideals F (exp u)) _).ge.trans
    (add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right fun _ _ _ => by positivity) ?_)⟩
  simp only [fun 𝔞 => (k 𝔞).diagonal_eq, sum_sigma']
  rw [mul_sum]
  have z {𝔫} (m : 𝔫 ∈ ideals F (exp (v - D - 1)) \ ideals F (exp u)) := (mem_ideals.1 (mem_sdiff.1 m).1).1
  have lg {𝔫 x} (z : 𝔫 ≠ ⊥) : 𝔫 ∈ ideals F (exp x) ↔ log 𝔫.absNorm ≤ x := by simp [mem_ideals, z, Real.log_le_iff_le_exp (absNorm_pos z)]
  have near {𝔫} (z : 𝔫 ≠ ⊥) : log 𝔫.absNorm ≤ pos (ν 𝔫) ∧ pos (ν 𝔫) ≤ D + log 𝔫.absNorm := by
    simpa [pos_eq_add (n 𝔫 z) (e 𝔫 z), Real.log_natCast_nonneg] using (lg (mem_ideals.1 (mem 𝔫 z)).1).1 (mem 𝔫 z)
  have le {𝔫} (z : 𝔫 ≠ ⊥) : ‖a 𝔫‖ ^ 2 / 𝔫.absNorm ≤ exp D * (exp ⌊pos (ν 𝔫)⌋₊ * ‖packet a (𝔞 𝔫) g ⌊pos (ν 𝔫)⌋₊ 0 (ν 𝔫)‖ ^ 2) := by
    have := Nat.floor_le (a := pos (ν 𝔫)) (Real.log_natCast_nonneg _)
    rw [norm_packet_sq (n 𝔫 z) (e 𝔫 z), one 𝔫 z, w.one _ ⟨by linarith, by linarith [Nat.lt_floor_add_one (pos (ν 𝔫))]⟩]
    simp only [norm_one, one_mul, one_pow, ← mul_assoc, ← Real.exp_add]
    exact le_mul_of_one_le_left (by positivity) (Real.one_le_exp (by linarith [near z]))
  rw [← sum_filter_ne_zero]
  refine sum_le_sum_of_injOn (fun 𝔫 => ⟨𝔞 𝔫, ⌊pos (ν 𝔫)⌋₊, ν 𝔫⟩) (fun 𝔫 m 𝔪 m' h => ?_) (image_subset_iff.2 fun 𝔫 m => ?_)
    (fun 𝔫 m => le (z (mem_filter.1 m).1)) fun _ _ _ => by positivity
  · replace m := z (mem_filter.1 m).1
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    exact mul_left_cancel₀ (mem_ideals.1 (mem 𝔫 m)).1 (by rw [e 𝔫 m, h.1, h.2.2, e 𝔪 (z (mem_filter.1 m').1)])
  obtain ⟨m, ne⟩ := mem_filter.1 m
  have z := z m
  simp only [Finset.mem_sdiff, lg z, not_le] at m
  simp only [mem_sigma, mem_Ico]
  refine ⟨mem 𝔫 z, ⟨Nat.le_floor (by linarith [near z]), (Nat.floor_lt (a := pos (ν 𝔫)) (Real.log_natCast_nonneg _)).2 (by linarith [near z])⟩,
    not_not.1 fun h => ne (le_antisymm ?_ (by positivity))⟩
  simpa [(k _).zero _ 0 _ h] using le z

end Automorphic.Fourth.Switch
