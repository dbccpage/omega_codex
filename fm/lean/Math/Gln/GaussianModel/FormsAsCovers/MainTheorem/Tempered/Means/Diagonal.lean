import Gln.GaussianModel.FormsAsCovers.MainTheorem.Tempered.Means.HarishChandraBound

namespace FormsAsCovers.Summit.Tempered.Mean

open Infinity Filter
open Capelli (Weights)
open Matrix (of)

variable {k : ℕ} {σ δ : ℝ} {μ : Bool → Fin (k + 2) → ℂ} {D : Module.End ℂ (Weights (k + 2))}

def Tied (s : ℂ) (t l : ℝ) : Prop := s = (t + 2 * l : ℝ) ∧ 0 ≤ t ∧ 0 ≤ l

def goal (k : ℕ) (δ : ℝ) (_ : ℂ) (t l : ℝ) : ℝ := (t + 2 * l + l) * (1 - δ) - (2 * (k + 1) : ℕ) * (t + 2 * l)

theorem orbit_tied (t l : ℝ) (w : Fin (k + 1) → ℂ) : orbit (t + 2 * l : ℝ) t l w = of.symm (unip ((t + 2 * l).exp • w) * pair l.exp (l.exp : ℂ)⁻¹) := by
  have ne : (k + 2 : ℂ) ≠ 0 := by norm_cast
  simp [funext_iff, Fin.forall_fin_succ (n := k + 1), Fin.forall_fin_succ (n := k), orbit, pair, unip_apply, first, second, (Fin.succ_ne_zero _).symm,
    (Fin.succ_succ_ne_one _).symm, Fin.succ_succ_ne_one, ← Complex.exp_neg, mul_right_comm _ (w 0), ← Complex.exp_add]
  ring_nf; simp

theorem Small.gains (h : Small σ μ Tied (goal k δ) D) : ∀ᶠ N in atTop, Gains σ μ δ N D := by
  obtain ⟨N, h⟩ := h
  refine (eventually_ge_atTop N).mono fun M le κ u φ R l a ker near => (h (a.mono le) ker).imp fun C h i => ?_
  have one := (near i).1; have pR := (one_le_pow₀ one).trans (near i).2
  have x := h.2 i _ ((R i).log - 2 * (l i).log) (l i).log ⟨rfl, by simpa using Real.log_le_log (by positivity) (near i).2, Real.log_nonneg one⟩
  simp only [avg_apply (ker.bump i), orbit_tied] at x
  rwa [goal, sub_add_cancel, Real.exp_sub, Real.exp_nat_mul, Real.exp_mul, Real.exp_add, Real.exp_log (by linarith), Real.exp_log (by linarith)] at x

variable (o : 0 ≤ σ) (pδ : 0 < δ) (room : 4 * σ + 4 * δ ≤ 1)
include o pδ room

theorem small_first : Small σ μ Tied (fun s t l => goal k δ s t l + ((1 - δ) * l - δ * t)) 1 := ⟨0, fun κ u φ a ker => by
  obtain ⟨⟨r, one, le⟩, ⟨A, _, below⟩, B, _, top⟩ := And.intro ker.exists_le (And.intro (a.below o 1) (harish_le_xi k o (by linarith) 1))
  obtain ⟨C, h⟩ := exists_first k (t := 4 * σ) (s := 1 - 2 * δ) (by positivity) (by linarith) one
  refine ⟨r * A * B * |C|, by positivity, fun i s t l ⟨e, pt, pl⟩ => ?_⟩
  rw [avg_apply (ker.bump i), e]
  refine (h (R := (t + 2 * l).exp) (A := r * A * B) (Real.one_le_exp pl) (Real.exp_le_exp.2 (by linarith)) (by positivity)
    fun w ne => (le i w (left_ne_zero_of_mul ne)).imp_right fun le => ?_).trans ?_
  · grw [norm_mul, le, Module.End.one_apply, below i _ (orbit_mem ..), top _ (orbit_mem ..), orbit_tied]; simp only [mul_assoc, le_rfl]
  gcongr; exact le_abs_self _
  simp only [← Real.exp_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_sub, Real.exp_le_exp, goal]; push_cast; linarith⟩

theorem eventually_small : ∀ᶠ K : ℝ in atTop, ∀ D : Module.End ℂ (Weights (k + 2)), D ∈ finiteOrder σ μ → (∀ φ s, IsBump φ → Commute (lift φ * stretch s) D) →
    (∃ N, ∀ ⦃κ : Type⦄ ⦃u : κ → _⦄, IsCoef σ μ N u → ∃ C, ∀ i t l, 0 ≤ t → 0 ≤ l → ‖D (u i) (point t l)‖ ≤ C * (-K * l).exp) → Small σ μ Tied (goal k δ) D := by
  obtain ⟨C, coef⟩ := exists_isCoef k o
  filter_upwards [eventually_ge_atTop ((C + 2 * (k + 1)) * (δ⁻¹ + 2))] with K big D fin comm h
  have x : Small σ μ Tied (fun _ t l => C * (t + 2 * l) + -K * l) D := h.imp fun N h κ u φ a ker => by
    obtain ⟨A, h⟩ := h (coef (κ := κ × NNReal) (s := (·.2)) (a.comp Prod.fst) (ker.comp Prod.fst) (·.2.2))
    refine ⟨|A|, abs_nonneg _, fun i s t l ⟨e, pt, pl⟩ => ?_⟩
    have x := h (i, .mk (t + 2 * l) (by positivity)) t l pt pl
    rw [map_smul, Weights.smul_apply, norm_mul, Complex.norm_of_nonneg (by positivity), inv_mul_le_iff₀ (by positivity)] at x
    grw [Real.exp_add, Real.exp_nat_mul, mul_left_comm, ← le_abs_self, e]
    exact le_of_eq_of_le (congrArg (fun D : Module.End ℂ (Weights (k + 2)) => ‖D (u i) (point t l)‖) (comm _ _ (ker.bump i))) x
  refine ((small_first o pδ room).mul fin).min x fun s t l m => (le_total l (δ * t)).imp (fun le => ⟨m, by nlinarith [m.2.2]⟩) fun le => ⟨m, ?_⟩
  have := mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ pδ).2 le) (show (0 : ℝ) ≤ C + 2 * (k + 1) by positivity)
  rw [goal]; push_cast
  linarith [mul_le_mul_of_nonneg_right big m.2.2, mul_nonneg (show 0 ≤ t + 2 * l + l by linarith [m.2]) (show 0 ≤ 1 - δ by linarith)]

theorem le_speed {A : Type*} [CommRing A] [Algebra ℂ A] {ρ : A →ₐ[ℂ] Module.End ℂ (Weights (k + 2))} (fin : ∀ a, ρ a ∈ finiteOrder σ μ) {χ : A →ₐ[ℂ] ℂ}
    (zero : ∀ D ∈ small fin Tied (goal k δ), χ D = 0) {b} (e : ρ b = speed 2 1) (int : IsIntegral ℂ (Ideal.Quotient.mk (small fin Tied (goal k δ)) b)) :
    3 * (1 - δ) - 4 * (k + 1) ≤ (χ b).re := by
  refine not_lt.1 fun lt => one_ne_zero ((map_one χ).symm.trans (zero_of_cancel zero int fun D ⟨N, h⟩ => ?_))
  obtain ⟨M, start⟩ := (small_first o pδ room).mul (fin D)
  refine ⟨N + M, fun κ u φ a ker => ?_⟩
  obtain ⟨⟨C, _, h⟩, B, _, start⟩ := And.intro (h (a.mono (by simp)) ker) (start (a.mono (by simp)) ker)
  have := sub_pos.2 lt
  refine ⟨B + C / (3 * (1 - δ) - 4 * (k + 1) - (χ b).re), by positivity, fun i s t l ⟨es, pt, pl⟩ => ?_⟩
  have split s x : (goal k δ s t x).exp = (goal k δ t t 0).exp * ((3 * (1 - δ) - 4 * (k + 1)) * x).exp := by rw [← Real.exp_add]; simp [goal]; ring
  have x := flow_up (w := C * (goal k δ t t 0).exp) (flow (ker.bump i) e t t 0 _ D (u i)) lt pl fun x m =>
    (h i _ _ _ ⟨by simp [mul_comm], pt, by simpa using m.1⟩).trans_eq (by rw [split]; simp [mul_assoc])
  replace start := start i t t 0 ⟨by simp, pt, le_rfl⟩
  simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at x start
  rw [show t + l * 2 = s by simp [es, mul_comm]] at x
  grw [one_mul, x, start, split s, add_le_of_nonpos_right (show (1 - δ) * 0 - δ * t ≤ 0 by nlinarith)]
  apply le_of_eq; ring

end FormsAsCovers.Summit.Tempered.Mean
