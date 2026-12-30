import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Bands.EvenFourierTransform
import Gln.GaussianModel.AllRanks.LabelsAndSlopes.Majorant

namespace FormsAsCovers.Graph.GraphBandOrders
open Grand Grand.Entry Real MeasureTheory Finset
open FormsAsCovers.Tube (ι ι_apply)
open scoped SchwartzMap RealInnerProductSpace ContDiff
noncomputable section
variable {d : ℕ} {f g f' g' : Euc (Fin d) → ℝ} {x : Euc (Fin d)} {C R : ℝ}
local notation "V" => Euc (Fin d)

def axis (i : Fin d) : V := ι (Pi.single i 1)

@[simp] theorem inner_axis (x : V) (i) : ⟪x, axis i⟫ = x i := by simp [axis, FormsAsCovers.Tube.inner_ι, Pi.single_apply]
@[simp] theorem axis_inner (x : V) (i) : ⟪axis i, x⟫ = x i := by rw [real_inner_comm, inner_axis]
@[simp] theorem norm_axis (i : Fin d) : ‖axis i‖ = 1 := by rw [norm_eq_sqrt_real_inner, inner_axis]; simp [axis]

def miss (x : V) : ℝ := ∑ i, (1 - cos (2 * π * x i))

theorem miss_nonneg (x : V) : 0 ≤ miss x := sum_nonneg fun _ _ => sub_nonneg.2 (cos_le_one _)

theorem miss_add (x : V) (v) : miss (x + ι v) = miss x := by simp [miss, mul_add, mul_comm (2 * π) (v _ : ℝ)]
theorem miss_sub (x : V) (v) : miss (x - ι v) = miss x := by rw [← miss_add _ v]; simp
@[simp] theorem miss_ι (v : Fin d → ℤ) : miss (ι v) = 0 := by rw [← zero_add (ι v), miss_add]; simp [miss]

theorem exists_near (x : V) : ∃ v, ‖x - ι v‖ ^ 2 ≤ miss x ∧ ‖x - ι v‖ ≤ d := by
  refine ⟨fun i => _root_.round (x i), ?_, (Test.norm_le_sum_abs _).trans <| (sum_le_sum (g := 1) fun i _ => (abs_sub_round (x i)).trans (by norm_num)).trans (by simp)⟩
  rw [← miss_sub x fun i => _root_.round (x i), EuclideanSpace.real_norm_sq_eq]
  refine sum_le_sum fun i _ => ?_
  have a := abs_sub_round (x i)
  simp only [PiLp.sub_apply, ι_apply]
  generalize x i - _root_.round (x i) = y at a
  have := cos_le_one_sub_mul_cos_sq (x := 2 * π * y) (by rw [abs_mul, abs_of_pos two_pi_pos]; nlinarith [pi_pos])
  rw [show 2 / π ^ 2 * (2 * π * y) ^ 2 = 8 * y ^ 2 by field_simp; ring] at this
  nlinarith [sq_nonneg y]

def Small (f : V → ℝ) : Prop := ∀ k : ℕ, ∃ C ≥ 0, ∀ x, (1 + ‖x‖) ^ k * |f x| ≤ C * miss x

theorem small_of_double (F : 𝓢(V, ℝ)) (z : ∀ v, F (ι v) = 0) (z' : ∀ v, fderiv ℝ F (ι v) = 0) : Small F := fun k => by
  have S := Schwartz.size_nonneg (k + 2) F
  refine ⟨(1 + d) ^ k * Schwartz.size (k + 2) F, by positivity, fun x => ?_⟩
  obtain ⟨v, a, b⟩ := exists_near x
  set r := ‖x - ι v‖ with e
  set M := (1 + d) ^ k * Schwartz.size (k + 2) F / (1 + ‖x‖) ^ k
  have M0 : 0 ≤ M := by positivity
  have m : ι v ∈ segment ℝ (ι v) x := left_mem_segment ..
  have n (y) (h : y ∈ segment ℝ (ι v) x) : ‖y - ι v‖ + ‖x - y‖ = r := by simpa [dist_eq_norm'] using dist_add_dist_of_mem_segment h
  have two (y) (h : y ∈ segment ℝ (ι v) x) : ‖fderiv ℝ (fderiv ℝ F) y‖ ≤ M := by
    have l : 1 + ‖x‖ ≤ (1 + d) * (1 + ‖y‖) := by
      nlinarith [n y h, norm_nonneg (y - ι v), norm_sub_norm_le x y, norm_nonneg y, d.cast_nonneg (α := ℝ)]
    rw [le_div_iff₀' (by positivity), ← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    grw [l, mul_pow, mul_assoc, ← Schwartz.le_size F (j := 2) (by omega) y]
    gcongr <;> simp
  have one (y) (h : y ∈ segment ℝ (ι v) x) : ‖fderiv ℝ F y‖ ≤ M * r := by
    have := (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le (fun y _ => (SchwartzMap.fderivCLM ℝ _ _ F).differentiableAt) two m h
    change ‖fderiv ℝ F y - fderiv ℝ F (ι v)‖ ≤ _ at this
    rw [z', sub_zero] at this
    exact this.trans (by gcongr; linarith [n y h, norm_nonneg (x - y)])
  have := (convex_segment ..).norm_image_sub_le_of_norm_fderiv_le (fun y _ => F.differentiableAt) one m (right_mem_segment ..)
  rw [z, sub_zero, mul_assoc, ← sq] at this
  grw [a] at this
  rwa [div_mul_eq_mul_div, le_div_iff₀' (by positivity)] at this

def Covered (f g : V → ℝ) : Prop := ∃ F G, IsPair F G ∧ (∀ v, F (ι v) = 0 ∧ G (ι v) = 0) ∧ ∀ x : V, 1 ≤ ‖x‖ → f x ≤ F x ∧ g x ≤ G x

theorem Covered.symm : Covered f g → Covered g f | ⟨F, G, h, z, l⟩ => ⟨G, F, h.symm, fun v => (z v).symm, fun x n => (l x n).symm⟩

theorem Covered.add {a b : V → ℝ} : Covered f g → Covered f' g' → (∀ x, a x ≤ f x + f' x ∧ b x ≤ g x + g' x) → Covered a b
  | ⟨_, _, h, z, l⟩, ⟨_, _, h', z', l'⟩, e => ⟨_, _, h.add h', by simp [z, z'], fun x n => by have := l x n; have := l' x n; have := e x; grind⟩

def lap (f : V → ℝ) (x : V) : ℝ := ∑ i, ((f (x + axis i) + f (x - axis i)) / 2 - f x)

theorem IsPair.lap (h : IsPair f g) : IsPair (lap f) fun x => -(miss x * g x) :=
  (IsPair.sum univ fun i => (h.shift (axis i)).sub h).congr (fun _ => rfl) fun x => by
    simp only [miss, sum_mul, ← sum_neg_distrib, inner_axis]; congr with i; ring

theorem cosh_ge {t : ℝ} (h : 1 / 2 ≤ t ^ 2) : 3 / 2 ≤ exp (-π) * cosh (2 * π * t) := by
  have a : 0.707 ≤ |t| := by nlinarith [sq_abs t, abs_nonneg t]
  have b : exp (2 * π * |t|) / 2 ≤ cosh (2 * π * t) := by
    rw [← cosh_abs, abs_mul, abs_of_pos two_pi_pos, cosh_eq]; linarith [exp_pos (-(2 * π * |t|))]
  have c : 1.24 ≤ -π + 2 * π * |t| := by nlinarith [pi_gt_three]
  grw [← b, mul_div, ← exp_add, ← c, ← quadratic_le_exp_of_nonneg (by norm_num)]; norm_num

theorem le_lap_gauss (two : d ≤ 2) (h : 1 ≤ ‖x‖) : gauss x / 100 ≤ lap gauss x := by
  have e : lap gauss x = gauss x * ∑ i, (exp (-π) * cosh (2 * π * x i) - 1) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
    rw [mul_sub, mul_one, cosh_eq, mul_div, mul_div, mul_add, mul_add]
    simp only [gauss, ← exp_add, norm_add_sq_real, norm_sub_sq_real, inner_axis, norm_axis]; ring_nf
  have big {t : ℝ} (h : 1 / 2 ≤ t ^ 2) (s : ℝ) (k : 1 ≤ t ^ 2 + s ^ 2) : 2.01 ≤ exp (-π) * cosh (2 * π * t) + exp (-π) * cosh (2 * π * s) := by
    have l (t : ℝ) : 1 + (-π + 2 * π * |t|) ≤ 2 * (exp (-π) * cosh (2 * π * t)) := by
      rw [← cosh_abs, abs_mul, abs_of_pos two_pi_pos, cosh_eq, add_comm 1]
      grw [add_one_le_exp, exp_add]; nlinarith [exp_pos (-(2 * π * |t|)), exp_pos (-π)]
    obtain a | a := le_total 0.51 |s|
    · nlinarith [l s, cosh_ge h, pi_gt_three]
    have a : 0.85 ≤ |t| := by nlinarith [sq_abs t, abs_nonneg t, sq_abs s, abs_nonneg s]
    have b : exp (2 * π * |t|) / 2 ≤ cosh (2 * π * t) := by
      rw [← cosh_abs, abs_mul, abs_of_pos two_pi_pos, cosh_eq]; linarith [exp_pos (-(2 * π * |t|))]
    have c : 2 ≤ -π + 2 * π * |t| := by nlinarith [pi_gt_three]
    grw [← b, mul_div, ← exp_add, ← c, ← quadratic_le_exp_of_nonneg (x := 2) (by norm_num), ← cosh_pos]; norm_num
  rw [e, div_eq_mul_inv]; gcongr; exact (gauss_pos x).le
  have n : 1 ≤ ∑ i, x i ^ 2 := by rw [← EuclideanSpace.real_norm_sq_eq]; exact one_le_pow₀ h
  clear e h
  interval_cases d
  · norm_num at n
  · simp only [Fin.sum_univ_one] at n ⊢; linarith [cosh_ge (t := x 0) (by linarith)]
  · simp only [Fin.sum_univ_two] at n ⊢
    obtain a | a := le_total (1 / 2) (x 0 ^ 2)
    · linarith [big a _ n]
    · linarith [big (t := x 1) (by linarith) (x 0) (by linarith)]

variable (two : d ≤ 2)
include two

theorem covered_of_bounded (l : ∀ x, f x ≤ C * miss x) (z : ∀ x, R ≤ ‖x‖ → f x ≤ 0) : Covered f fun _ => 0 := by
  have p : IsPair (fun x : V => miss x * lap gauss x) fun x => miss x * lap gauss x :=
    (isPair_gauss.lap.symm.lap.mul (-1)).congr (fun x => by simp only [lap, axis, miss_add, miss_sub, mul_sum]; congr with i; ring) (by simp)
  refine ⟨_, _, p.mul (100 * |C| / exp (-π * R ^ 2)), by simp, fun x n => ?_⟩
  have m := miss_nonneg x
  have g := gauss_pos x
  grw [← le_lap_gauss two n]
  refine ⟨(le_total R ‖x‖).elim (fun h => (z x h).trans (by positivity)) fun h => ?_, by positivity⟩
  have : exp (-π * R ^ 2) ≤ gauss x := by simp only [gauss, neg_mul]; gcongr
  grw [l, ← this]; field_simp; nlinarith [le_abs_self C]

omit two in
theorem exists_slow {w : V → ℝ} (h : ∀ k : ℕ, ∃ C, ∀ x, (1 + ‖x‖) ^ k * |w x| ≤ C) : ∃ f g, IsPair f g ∧ (∀ x : V, 1 / 2 ≤ ‖x‖ → f x = 0) ∧ ∀ x, w x ≤ g x := by
  have b := isBump_round (E := V) one_half_pos
  have p : IsPair (Entry.round V (1 / 2)) _ := ⟨⟨_, rfl⟩, b.even, fun _ => rfl⟩
  obtain ⟨B, e⟩ := p.symm.schwartz
  rw [← e] at p
  have B0 (x) : 0 ≤ B x := p.cosine_eq x ▸ b.definite _
  obtain ⟨M, M0, even, -, l⟩ := Label.exists_majorant (fun z : V × V => z.1 + z.2) (fun z => |w z.1| * ‖B z.2‖) fun k => by
    obtain ⟨C, l⟩ := h k
    refine ⟨C * Schwartz.size k B, fun ⟨x, y⟩ => ?_⟩
    have : 1 + ‖x + y‖ ≤ (1 + ‖x‖) * (1 + ‖y‖) := by nlinarith [norm_add_le x y, norm_nonneg x, norm_nonneg y]
    have := Schwartz.size_nonneg k B
    dsimp only; grw [‹1 + ‖x + y‖ ≤ _›, mul_pow, mul_mul_mul_comm, Schwartz.apply_le_size, l]
  have q : IsPair M _ := ⟨⟨_, rfl⟩, even, fun _ => rfl⟩
  have int (F : 𝓢(V, ℝ)) {a : V → V} (c : Continuous a) : Integrable fun y => B y * F (a y) :=
    B.integrable.mul_bdd (by fun_prop) (.of_forall fun _ => F.norm_le_seminorm ℝ _)
  have pos : 0 < ∫ y, B y * B y := integral_pos_of_integrable_nonneg_nonzero (x := 0) (by fun_prop) (int B continuous_id) (fun _ => mul_self_nonneg _)
    (mul_self_ne_zero.2 (p.integral_eq ▸ b.integral_pos.ne'))
  refine ⟨_, _, (q.symm.prod p).mul (2 / ∫ y, B y * B y), fun x n => by rw [b.support n]; simp, fun x => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ pos, ← integral_const_mul, ← integral_const_mul]
  refine integral_mono ((int B continuous_id).const_mul _) (((int M (continuous_const_add x)).add (int M (continuous_sub_left x))).congr
    (.of_forall fun y => by simp only [Pi.add_apply]; ring)) fun y => ?_
  have := l (x, y)
  simp only [norm_of_nonneg (B0 y)] at this ⊢
  have B := B0 y
  grw [← this, ← M0, ← le_abs_self]; linarith

omit two in
theorem fderiv_even (h : ∀ u, f (-u) = f u) : fderiv ℝ f 0 = 0 := by
  have := (ContinuousLinearEquiv.neg ℝ).comp_right_fderiv (f := f) (x := 0)
  ext w
  simpa [Function.comp_def, h, self_eq_neg] using DFunLike.congr_fun this w

theorem Small.covered (h : Small f) : Covered f fun _ => 0 := by
  have b := isBump_round (E := V) one_half_pos
  have p : IsPair (Entry.round V (1 / 2)) _ := ⟨⟨_, rfl⟩, b.even, fun _ => rfl⟩
  obtain ⟨B, e⟩ := p.symm.schwartz
  rw [← e] at p
  obtain ⟨a, a', q, z, l⟩ := exists_slow (w := fun x => (1 + ‖x‖) * (|f x| / miss x + ‖B x‖)) fun k => by
    obtain ⟨C, C0, l⟩ := h (k + 1)
    refine ⟨C + Schwartz.size (k + 1) B, fun x => ?_⟩
    have := miss_nonneg x
    rw [abs_of_nonneg (by positivity), ← mul_assoc, ← pow_succ, mul_add, mul_div]
    exact add_le_add (div_le_of_le_mul₀ this C0 (l x)) (Schwartz.apply_le_size ..)
  have r := q.sub (p.mul (a 0))
  obtain ⟨F, e⟩ := r.schwartz
  rw [← e] at r
  have far (x : V) (n : 1 / 2 ≤ ‖x‖) : F x = 0 := by rw [e]; simp only [z x n, b.support n]; simp
  have one {v : Fin d → ℤ} (n : v ≠ 0) : 1 / 2 < ‖ι v‖ := by
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    exact one_half_lt_one.trans_le (le_trans (by simpa using mod_cast Int.one_le_abs n) (PiLp.norm_apply_le (ι v) i))
  have zero (v) : F (ι v) = 0 := if n : v = 0 then by rw [e, n, map_zero]; simp only [b.zero]; simp else far _ (one n).le
  obtain ⟨C, -, s⟩ := small_of_double F zero (fun v => if n : v = 0 then by simpa [n] using fderiv_even r.even else
    (Filter.EventuallyEq.fderiv_eq (f := fun _ => 0) ((continuousAt_const.eventually_lt continuous_norm.continuousAt (one n)).mono fun x n => far x n.le)).trans (by simp)) 0
  obtain ⟨D, -, t⟩ := h 0
  obtain ⟨G, e'⟩ := r.symm.schwartz
  rw [← e'] at r
  simp only [pow_zero, one_mul, abs_le] at s t
  have A : Covered (fun x => miss x * G x) fun x => -lap F x :=
    ⟨_, _, r.lap.symm.mul (-1), fun v => by simp only [lap, axis, ← map_add, ← map_sub, zero]; simp, by simp⟩
  have B₁ := covered_of_bounded two (f := lap F) (C := d * (2 * C)) (R := 2) (fun x => by
    refine (sum_le_sum (g := fun _ => 2 * C * miss x) fun i _ => ?_).trans (by simp [mul_assoc])
    have u := s (x + axis i); have w := s (x - axis i)
    simp only [axis, miss_add, miss_sub] at u w ⊢; linarith [s x]) fun x n => sum_nonpos fun i _ => by
      rw [far x (by linarith), far _ (by linarith [norm_le_add_norm_add x (axis i), norm_axis i]), far _ (by linarith [norm_sub_norm_le x (axis i), norm_axis i])]; simp
  have B₂ := covered_of_bounded two (f := fun x => f x - miss x * G x) (C := D + SchwartzMap.seminorm ℝ 0 0 G) (R := a 0)
    (fun x => by nlinarith [t x, miss_nonneg x, (abs_le.1 (G.norm_le_seminorm ℝ x)).1]) fun x n => by
      obtain m | m := (miss_nonneg x).eq_or_lt
      · simpa [← m] using (t x).2
      rw [sub_nonpos, ← div_le_iff₀' m, e']
      grw [le_abs_self (f x)]
      have B0 : 0 ≤ B x := p.cosine_eq x ▸ b.definite _
      have := l x
      rw [norm_of_nonneg B0] at this
      dsimp only; nlinarith [norm_nonneg x, div_nonneg (abs_nonneg (f x)) m.le]
  exact (A.add B₁.symm fun _ => ⟨le_rfl, le_rfl⟩).add B₂ (by simp)

end
end FormsAsCovers.Graph.GraphBandOrders
