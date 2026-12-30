import Gln.GaussianModel.FormsAsCovers.Period.Divisors.Kernel
import Gln.GaussianModel.FormsAsCovers.FibrePowers.Bands.PositivePart

namespace FormsAsCovers.Period.Delay

open GaussianFoundations GaussianFoundations.Rules FormsAsCovers.Powers.Bands Filter Topology MeasureTheory Real
open GaussianFoundations.Zeros (flowTestFunctions URep Spectrum)
open Complex (I)
open scoped Matrix.Norms.Frobenius

variable {L : Lin} [World L] {Z : GaussianFoundations.Flow} {C : Square L Z} [C.Wide] {S : Spectrum Z} {A B : ℕ → Z → ℝ} {θ θ' P : Z → ℝ} {c r ε K M : ℝ}

variable (S A θ) in
structure TestApproximation : Prop where
  test (n) : A n ∈ flowTestFunctions Z
  continuous : Continuous θ
  lim (z) : Tendsto (A · z) atTop (𝓝 (θ z))
  bound {c : ℝ} : |c| ≤ 1 → ∃ M, ∀ n, Bound c M (A n)
  le : ∃ g : (Z → ℂ) × ℝ → ℝ, Summable g ∧ ∀ n (σ : URep Z) (t : ℝ), S.m σ.char t * ‖σ.hat (1 / 2 + t * I) (A n)‖ ^ 2 ≤ g (σ.char, t)
  zero (σ : URep Z) (t : ℝ) : σ.Irreducible → S.m σ.char t ≠ 0 → ∀ᶠ n in atTop, σ.hat (1 / 2 + t * I) (A n) = 0

theorem bound_limit (lim : ∀ z, Tendsto (A · z) atTop (𝓝 (θ z))) (b : ∀ n, Bound c M (A n)) : Bound c M θ := fun z => le_of_tendsto' (lim z).abs (b · z)

theorem mul_sq_le {m x y z : ℝ} (p : 0 ≤ m) (o : 0 ≤ z) (l : z ≤ x + y) : m * z ^ 2 ≤ 2 * (m * x ^ 2 + m * y ^ 2) := by
  grw [l]; linarith [mul_nonneg p (sq_nonneg (x - y))]

theorem TestApproximation.add (a : TestApproximation S A θ) (b : TestApproximation S B θ') : TestApproximation S (A + B) (θ + θ') := by
  have hat (σ : URep Z) (s n) := σ.hat_add s (Zeros.flowTestFunctions.isBdd (a.1 n)) (Zeros.flowTestFunctions.isBdd (b.1 n))
  obtain ⟨⟨_, s, x⟩, _, t, y⟩ := And.intro a.le b.le
  refine ⟨fun n => add_mem (a.1 n) (b.1 n), a.2.add b.2, fun z => (a.3 z).add (b.3 z), fun l => ⟨_, fun n => ((a.4 l).choose_spec n).add ((b.4 l).choose_spec n)⟩,
    ⟨_, (s.add t).mul_left 2, fun n σ t => ?_⟩, fun σ t i n => ((a.6 σ t i n).and (b.6 σ t i n)).mono fun n z => by rw [Pi.add_apply, hat, z.1, z.2, add_zero]⟩
  grw [← x n, ← y n, Pi.add_apply, hat]; exact mul_sq_le (mult_nonneg ..) (norm_nonneg _) (norm_add_le ..)

theorem exists_plain (Z : GaussianFoundations.Flow) (r K : ℝ) : ∃ P ∈ flowTestFunctions Z, 0 ≤ P ∧ (∀ z, |Z.pos z| ≤ r → K ≤ P z) ∧
    ∀ σ : URep Z, σ.Irreducible → σ.char ≠ 1 → ∀ s, σ.hat s P = 0 := by
  let f : ContDiffBump (0 : ℝ) := ⟨|r| + 1, |r| + 2, by positivity, by linarith⟩
  refine ⟨fun z => f (Z.pos z) * |K|, Zeros.flowTestFunctions.comp_pos (f.contDiff.mul contDiff_const) f.hasCompactSupport.mul_right,
    fun _ => mul_nonneg f.nonneg (abs_nonneg _), fun z l => ?_, fun σ i n s => ?_⟩
  · simpa [f.one_of_mem_closedBall (x := Z.pos z) (by simp [f]; linarith [le_abs_self r])] using le_abs_self K
  rw [σ.hat_pos_mul s f (c := fun _ => |K|) fun _ _ => rfl, i.mean_one n, smul_zero]

variable (G : S.Gives C.energy)
include G

theorem TestApproximation.isTheta (h : TestApproximation S A θ) (pos : ∀ n, 0 ≤ A n) : IsTheta C θ := by
  have fin (n) : C.Fin (A n) := (G.of_test (h.1 n) (pos n)).1
  obtain ⟨⟨M, a⟩, ⟨M', b⟩, g, sum, le⟩ := And.intro (h.bound (c := 1) (by simp)) (And.intro (h.bound (c := -1) (by simp)) h.le)
  have dom (n z) := le_min (a n z) (b n z)
  have dom' (z) := le_of_tendsto' (h.lim z).abs (dom · z)
  have abs (z) := abs_of_nonneg ((abs_nonneg _).trans (dom' z))
  have int := ((exists_size_le Z).choose_spec (M := max M M') (A := fun z => min (M * exp ((1 - 1 / 2) * Z.pos z)) (M' * exp ((-1 - 1 / 2) * Z.pos z))) (by fun_prop)
    (Bound.mono (fun z => (abs z).trans_le (min_le_left ..)) (le_max_left ..)) (Bound.mono (fun z => (abs z).trans_le (min_le_right ..)) (le_max_right ..))).1
  have near := tendsto_integral_of_dominated_convergence (F := fun n z => |θ z - A n z|) _ (fun n => (h.2.sub (Zeros.flowTestFunctions.continuous (h.1 n))).abs.aestronglyMeasurable)
    (int.add int) (fun n => .of_forall fun z => (abs_abs _).trans_le ((abs_sub ..).trans (add_le_add (dom' z) (dom n z)))) (.of_forall fun z => ((h.3 z).const_sub _).abs)
  have e (χ t) : (∀ n, ‖S.m χ t * Zeros.normSq χ t (A n)‖ ≤ |g (χ, t)|) ∧ ∀ᶠ n in atTop, S.m χ t * Zeros.normSq χ t (A n) = 0 := by
    obtain z | z := eq_or_ne (S.m χ t) 0
    · simp [z]
    obtain ⟨σ, i, rfl⟩ := S.irr z
    simp only [σ.normSq_eq t (Zeros.flowTestFunctions.isBdd (h.1 _))]
    exact ⟨fun n => abs_le_abs_of_nonneg (mul_nonneg (mult_nonneg ..) (sq_nonneg _)) (le n σ t), (h.zero σ t i z).mono fun n z => by rw [z]; simp⟩
  have energy := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun n (x : (Z → ℂ) × ℝ) => S.m x.1 x.2 * Zeros.normSq x.1 x.2 (A n)) (g := fun _ => 0) sum.abs
    (fun x => tendsto_nhds_of_eventually_eq (e x.1 x.2).2) (.of_forall fun n x => (e x.1 x.2).1 n)
  refine ⟨fun z => ge_of_tendsto' (h.3 z) (pos · z), h.2, int.mono' h.2.aestronglyMeasurable (.of_forall dom'), fun ε p => ?_⟩
  obtain ⟨n, u, v⟩ := ((energy.eventually_le_const (u := ε) (by simpa)).and (near.eventually_le_const (u := ε) (by simpa))).exists
  exact ⟨_, fin n, by linarith [show 2 * C.E (A n) ≤ ε from (G.hasSum (fin n)).tsum_eq.ge.trans u], v⟩

theorem exists_summable (a : P ∈ flowTestFunctions Z) (l : ∀ n (σ : URep Z) (t : ℝ), ‖σ.hat (1 / 2 + t * I) (A n)‖ ≤ K * ‖σ.hat (1 / 2 + t * I) P‖) :
    ∃ g : (Z → ℂ) × ℝ → ℝ, Summable g ∧ ∀ n (σ : URep Z) (t : ℝ), S.m σ.char t * ‖σ.hat (1 / 2 + t * I) (A n)‖ ^ 2 ≤ g (σ.char, t) := by
  obtain ⟨r, inside⟩ := exists_inside (Zeros.flowTestFunctions.compact a)
  obtain ⟨M, m⟩ := (Zeros.flowTestFunctions.compact a).exists_bound_of_continuous (Zeros.flowTestFunctions.continuous a)
  obtain ⟨Q, q, pos, big, -⟩ := exists_plain Z r M
  have sum := (G.hasSum (G.of_test (add_mem a q) fun z => (lt_or_ge r |Z.pos z|).elim (by simpa [inside z ·] using pos z)
    fun l => neg_le_iff_add_nonneg'.1 ((neg_le_abs _).trans ((m z).trans (big z l)))).1).summable.add (G.hasSum (G.of_test q pos).1).summable
  refine ⟨_, (sum.mul_left 2).mul_left (K ^ 2), fun n σ t => ?_⟩
  have o := mult_nonneg S σ.char t
  dsimp only
  grw [l, mul_pow, mul_left_comm, σ.normSq_eq t (Zeros.flowTestFunctions.isBdd (add_mem a q)), σ.normSq_eq t (Zeros.flowTestFunctions.isBdd q),
    σ.hat_add _ (Zeros.flowTestFunctions.isBdd a) (Zeros.flowTestFunctions.isBdd q)]
  exact mul_le_mul_of_nonneg_left (mul_sq_le o (norm_nonneg _) (norm_le_add_norm_add ..)) (sq_nonneg _)

theorem exists_signed (a : P ∈ flowTestFunctions Z) (start : Starts r P) (k : 2 ≤ K) (e : 0 < ε) : ∃ A θ, TestApproximation S A θ ∧
    (∀ n, Starts r (A n) ∧ Bound (1 / 4) ε (A n - P)) ∧ ∀ c ≥ -K, ∃ M, ∀ n, Bound c M (A n) := by
  choose M bound using exists_bound a
  obtain ⟨F, few⟩ := Zeros.flowTestFunctions.finite a
  obtain ⟨η, p, small⟩ := exists_pos_mul_lt e (M (1 / 4))
  obtain ⟨δ, d, prod⟩ := exists_product (one_le_two.trans k) p
  obtain ⟨s, h, sum, le, kill⟩ := exists_steps S F d
  obtain ⟨κ, late, zero, near, size⟩ := prod s h sum le
  have all (c) (l : c ≥ -K) : ∃ M, ∀ n, Bound c M (act (κ n) P) := let ⟨C, _, b⟩ := size c l
    ⟨_, fun n => bound c _ C fun t => (b n t).1.trans (le_mul_of_one_le_right ((norm_nonneg _).trans (b n t).1) (by simp [sq_nonneg]))⟩
  obtain ⟨C, D, b⟩ := size 0 (by linarith)
  have step (n z) : ‖(act (κ (n + 1)) P z - act (κ n) P z) / exp ((0 - 1 / 2) * Z.pos z)‖ ≤ h n ^ 2 * D * M 0 := by
    rw [norm_div, norm_of_nonneg (exp_pos _).le, div_le_iff₀ (exp_pos _)]; simpa using bound 0 _ _ (b n · |>.2) z
  replace sum := (sum.mul_right D).mul_right (M 0)
  have cont (n) := Zeros.flowTestFunctions.continuous (act_mem a (κ n))
  refine ⟨fun n => act (κ n) P, fun z => (∑' n, (act (κ (n + 1)) P z - act (κ n) P z) / exp ((0 - 1 / 2) * Z.pos z)) * exp ((0 - 1 / 2) * Z.pos z) + act (κ 0) P z,
    ⟨fun _ => act_mem a _, ((continuous_tsum (fun n => ((cont _).sub (cont _)).div (by fun_prop) (by simp)) sum step).mul (by fun_prop)).add (cont 0), fun z => ?_,
      fun l => all _ (by linarith [abs_le.1 l]), exists_summable G (K := C) a fun n σ t => ?_, fun σ t i n => ?_⟩, fun n => ⟨start.act (late n), ?_⟩, all⟩
  · refine (((sum.of_norm_bounded (step · z)).hasSum.tendsto_sum_nat.mul_const _).add_const _).congr fun n => ?_
    rw [← Finset.sum_div, Finset.sum_range_sub fun n => act (κ n) P z]; simp
  · rw [hat_act a, norm_smul]; gcongr; simpa using (b n (-t)).1
  · simp only [hat_act a]
    by_cases m : σ.char ∈ F
    · exact (zero t ((em _).imp_right (kill _ m t · n))).mono fun _ z => by rw [z, zero_smul]
    · exact .of_forall fun _ => by rw [few σ i m, smul_zero]
  simpa using (bound _ _ _ (near n)).mono (M' := ε) (by linarith)

variable [Zeros.Riemann]

theorem exists_large (r M : ℝ) : ∃ (A : ℕ → Z → ℝ) (θ P : Z → ℝ) (K : ℝ), IsTheta C θ ∧ P ∈ flowTestFunctions Z ∧ (∀ z, Tendsto (A · z) atTop (𝓝 (θ z))) ∧
    (∀ n, A n ∈ flowTestFunctions Z ∧ 0 ≤ A n ∧ (∀ c, |c| ≤ 1 → Bound c K (A n)) ∧ ∀ z, Z.pos z ∈ Set.Icc r (r + 1) → M ≤ A n z) ∧ ∀ (σ : URep Z) (t : ℝ),
      (∀ n, ‖σ.hat (1 / 2 + t * I) (A n)‖ ≤ ‖σ.hat (1 / 2 + t * I) P‖) ∧ (σ.Irreducible → S.m σ.char t ≠ 0 → ∀ᶠ n in atTop, σ.hat (1 / 2 + t * I) (A n) = 0) := by
  obtain ⟨Q, q, pos, big, plain⟩ := exists_plain Z (|r| + 1) (M + 2 * exp ((0 - 1 / 2) * r))
  obtain ⟨K, curveThetaIntegral⟩ := exists_curveThetaIntegral q 0
  obtain ⟨δ, d, l⟩ := exists_pos_mul_lt one_pos K
  obtain ⟨s, h, sum, small, kill⟩ := exists_steps S {1} (lt_min one_pos d)
  obtain ⟨one, small⟩ := le_min_iff.1 small
  obtain ⟨P, p, le, zero⟩ := exists_comb q pos s
  have k (σ : URep Z) (t : ℝ) (i : σ.Irreducible) (n : S.m σ.char t ≠ 0) : σ.hat (1 / 2 + t * I) P = 0 ∨ ∃ n, cos (t * h n) = 0 := by
    by_cases o : σ.char = 1
    · exact (em (t ∈ s)).imp (fun e => zero σ t (.inl ⟨e, by rintro rfl; simp [o, S.zeta, Zeros.Riemann.centre] at n⟩)) (kill _ (by simp [o]) t · n)
    · exact .inl (zero σ t (.inr (plain σ i o _)))
  obtain ⟨θ, u, lim⟩ := exists_theta_limit G sum one p (pos.trans le) k
  obtain ⟨⟨R, inside⟩, B, b⟩ := And.intro (exists_inside (Zeros.flowTestFunctions.compact p)) (Powers.Bands.exists_bound (Zeros.flowTestFunctions.continuous p) (Zeros.flowTestFunctions.compact p))
  refine ⟨(spreads h · P), θ, P, exp (1 / 2 * 1) * (exp (1 * |R|) * B), u, p, lim, fun n => ⟨spreads_mem p h n, spreads_nonneg (pos.trans le) h n,
    fun c l => ((b.inside inside c).spreads h n).mono ?_, fun z m => ?_⟩, fun σ t => ?_⟩
  · have := b.nonneg
    grw [sum.sum_le_tsum _ fun _ _ => sq_nonneg _, one, (sq_le_one_iff_abs_le_one c).2 l, show |c| * R ≤ 1 * |R| by grw [← l, ← le_abs_self R]]
  · obtain ⟨f, -, -, near⟩ := exists_limit sum one q
    have := curveThetaIntegral.nonneg
    replace near (n) : |f z - spreads h n Q z| ≤ exp ((0 - 1 / 2) * r) := by
      refine (near curveThetaIntegral n z).trans ?_
      grw [show ∑' k, h (k + n) ^ 2 ≤ _ from tsum_comp_le_tsum_of_inj sum (fun _ => sq_nonneg _) (add_left_injective n), small, mul_assoc _ K, l]
      simpa using m.1
    have := spreads_nonneg (sub_nonneg.2 le) h n z
    simp only [map_sub, Pi.sub_apply, Pi.zero_apply] at this
    linarith [abs_le.1 (near n), abs_le.1 (show |f z - Q z| ≤ _ from near 0),
      big z (abs_le.2 ⟨by linarith [m.1, neg_abs_le r], by linarith [m.2, le_abs_self r]⟩)]
  simp only [hat_spreads p]
  refine ⟨fun n => ?_, fun i n => (k σ t i n).elim (fun z => .of_forall fun _ => by rw [z, smul_zero]) fun ⟨j, z⟩ =>
    (eventually_gt_atTop j).mono fun n l => by rw [Finset.prod_eq_zero (Finset.mem_range.2 l) z, zero_smul]⟩
  rw [norm_smul, norm_prod]
  exact mul_le_of_le_one_left (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun _ _ => abs_cos_le_one _)

theorem exists_cover (a : ∀ n, A n ∈ flowTestFunctions Z) (start : ∀ n, Starts r (A n)) (b : ∀ n, Bound (-2) M (A n)) :
    ∃ B θ, IsTheta C θ ∧ TestApproximation S B θ ∧ ∀ n z, |A n z| ≤ B n z := by
  obtain ⟨Q, θ, P, K, u, p, lim, q, hat⟩ := exists_large G r (M * exp ((-2 - 1 / 2) * r))
  choose R inside using fun n => exists_inside (Zeros.flowTestFunctions.compact (a n))
  let κ (n : ℕ) : Kernel := ∑ j ∈ .range (⌊R n - r⌋₊ + 1 + n), .single (j : ℝ) (exp (-2 * j))
  have eq (n z) : act (κ n) (Q n) z = ∑ j ∈ .range (⌊R n - r⌋₊ + 1 + n), (exp (-2 * j) • slide j (Q n)) z := by simp [κ]
  have k := ((q 0).2.2.1 0 (by simp)).nonneg
  have term {f : Z → ℝ} {c} (l : |c| ≤ 1) (b : Bound c K f) (j : ℕ) : Bound c (exp (-j) * K) (exp (-2 * j) • slide j f) := ((b.slide j).smul _).mono <| by
    rw [abs_exp, ← mul_assoc, ← exp_add]; gcongr; nlinarith [abs_le.1 l, j.cast_nonneg (α := ℝ)]
  have sum := summable_exp_neg_nat.mul_right K
  have t := IsTheta.tsum (fun j : ℕ => (u.slide j).smul (exp_pos (-2 * j)).le) sum fun c l => term l (bound_limit lim fun n => (q n).2.2.1 c l)
  refine ⟨fun n => act (κ n) (Q n), _, t.2, ⟨fun n => act_mem (q n).1 _, t.2.2, fun z => ?_, fun {c} l => ⟨∑' j : ℕ, exp (-j) * K, fun n z => ?_⟩,
    exists_summable G (K := ∑' j : ℕ, exp (-j)) p fun n σ t => ?_, fun σ t i n => ((hat σ t).2 i n).mono fun n z => by rw [hat_act (q n).1, z, smul_zero]⟩, fun n z => ?_⟩
  · refine (tendsto_tsum_of_dominated_convergence (f := fun n (j : ℕ) => if j ∈ Finset.range (⌊R n - r⌋₊ + 1 + n) then (exp (-2 * j) • slide j (Q n)) z else 0)
      (sum.mul_right (exp ((0 - 1 / 2) * Z.pos z))) (fun j => ?_) (.of_forall fun n j => ?_)).congr fun n => ?_
    · exact (((lim _).const_mul _).const_mul _).congr' ((eventually_gt_atTop j).mono fun n l => (ite_eq_left (Finset.mem_range.2 (by omega))).symm)
    · split_ifs
      exacts [term (by simp) ((q n).2.2.1 0 (by simp)) j z, by rw [norm_zero]; positivity]
    rw [eq, tsum_eq_sum fun _ m => ite_eq_right m]; exact Finset.sum_congr rfl fun _ m => ite_eq_left m
  · grw [eq, Finset.abs_sum_le_sum_abs, ← sum.sum_le_tsum (.range (⌊R n - r⌋₊ + 1 + n)) fun _ _ => by positivity, Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => term l ((q n).2.2.1 c l) j z
  · grw [hat_act (q n).1, norm_smul, (hat σ t).1, map_sum, norm_sum_le, ← summable_exp_neg_nat.sum_le_tsum (.range (⌊R n - r⌋₊ + 1 + n)) fun _ _ => by positivity]
    gcongr with j
    simp [Complex.norm_exp]; linarith [j.cast_nonneg (α := ℝ)]
  have pos (j : ℕ) (_ : j ∈ Finset.range (⌊R n - r⌋₊ + 1 + n)) : 0 ≤ (exp (-2 * j) • slide j (Q n)) z := mul_nonneg (exp_pos _).le (slide_nonneg (q n).2.1 j z)
  dsimp only; rw [eq]
  by_cases o : A n z = 0
  · simpa only [o, abs_zero] using Finset.sum_nonneg pos
  have lo := Nat.floor_le (sub_nonneg.2 (not_lt.1 (mt (start n z) o)))
  have hi := Nat.lt_floor_add_one (Z.pos z - r)
  have := Nat.floor_mono (sub_le_sub_right (le_of_abs_le (not_lt.1 (mt (inside n z) o))) r)
  refine le_trans ?_ (Finset.single_le_sum pos (a := ⌊Z.pos z - r⌋₊) (Finset.mem_range.2 (by omega)))
  generalize ⌊Z.pos z - r⌋₊ = j at lo hi
  have := (b n).nonneg
  grw [b n z, Pi.smul_apply, smul_eq_mul, slide_apply, ← (q n).2.2.2 _ (by constructor <;> simp <;> linarith), mul_left_comm _ M, mul_left_comm _ M, ← exp_add, ← exp_add]
  gcongr; linarith

theorem exists_theta_profile_approx (a : P ∈ flowTestFunctions Z) (start : Starts r P) (k : 2 ≤ K) (e : 0 < ε) :
    ∃ θ θ', IsTheta C θ ∧ IsTheta C θ' ∧ Starts r (θ - θ') ∧ Bound (1 / 4) ε (θ - θ' - P) ∧ ∃ M, Bound (-K) M (θ - θ') := by
  obtain ⟨A, f, h, near, bound⟩ := exists_signed G a start k e
  obtain ⟨B, θ, u, b, le⟩ := exists_cover G h.1 (near · |>.1) (bound (-2) (by linarith)).choose_spec
  refine ⟨f + θ, θ, (h.add b).isTheta G fun n z => neg_le_iff_add_nonneg'.1 ((neg_le_abs _).trans (le n z)), u, ?_⟩
  rw [add_sub_cancel_right]
  exact ⟨fun z l => tendsto_nhds_unique (h.3 z) (by simp [(near _).1 z l]), bound_limit (A := (A · - P)) (fun z => (h.3 z).sub_const _) (near · |>.2),
    (bound _ le_rfl).imp fun _ => bound_limit h.3⟩

end FormsAsCovers.Period.Delay
