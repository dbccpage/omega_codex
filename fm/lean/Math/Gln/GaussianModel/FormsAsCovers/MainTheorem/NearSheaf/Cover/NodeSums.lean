import Gln.GaussianModel.FormsAsCovers.Correspondence.CharacterMeans
import Gln.GaussianModel.RankTwo.Automorphic.Primes.ConvolutionPole

namespace FormsAsCovers.Summit.Near

open FormsAsCovers.Close Filter Topology MeasureTheory Real Finset
open GaussianFoundations.Ideles (Place pnorm DegOne)

variable {F : Type} [Field F] [NumberField F] {Y : GaussianFoundations.Flow} {Fr : DegOne F → Y} {θ : Y → ℝ} {B ε : ℝ}

variable (F) in
theorem exists_weights_le : ∃ M, ∀ᶠ L in atTop, ∀ s : Finset (DegOne F), (∀ v ∈ s, |log (pnorm v.1) - L| ≤ 1) → ∑ v ∈ s, Close.weight v ≤ M := by
  let u (t : ℝ) := max 0 (2 - |t|)
  have k : HasCompactSupport u := .intro (isCompact_closedBall 0 2) fun t n => by simp at n; simpa [u] using n.le
  refine ⟨_, ((tendsto_smooth (F := F) (g := fun _ => 1) (r := 1) Automorphic.Primes.mean_one (by simp) (by fun_prop) k).eventually_le_const (lt_add_one _)).mono
    fun L le s near => le_trans ?_ le⟩
  refine (sum_le_sum fun v m => ?_).trans ((summable_window k _ L).sum_le_tsum s fun v _ => by have := weight_nonneg v; positivity)
  rw [mul_one]; exact le_mul_of_one_le_right (weight_nonneg v) (le_max_of_le_right (by linarith [near v m]))

variable (F) in
theorem eventually_higher (pos : 0 < ε) : ∀ᶠ L in atTop, ∀ (s : Finset (Place F)) (j : Place F → ℕ),
    (∀ 𝔭 ∈ s, |j 𝔭 * log (pnorm 𝔭) - L| ≤ 1 ∧ ¬((pnorm 𝔭).Prime ∧ j 𝔭 = 1)) → ∑ 𝔭 ∈ s, exp (-L) * log (pnorm 𝔭) ≤ ε := by
  classical
  obtain ⟨S, sum⟩ := Automorphic.Primes.higher (F := F) (σ := 3 / 4) (by norm_num)
  have t : Tendsto (fun L : ℝ => 8 * exp (-((L + -7) / 8)) * S) atTop (𝓝 (8 * 0 * S)) :=
    ((tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_atTop_add_const_right _ _ tendsto_id).atTop_div_const (by simp))).const_mul _).mul_const _
  filter_upwards [t.eventually_le_const (u := ε) (by simpa), eventually_gt_atTop 1] with L small one s j h
  refine le_trans ?_ small
  grw [← sum_le_hasSum (s.image fun 𝔭 => (𝔭, j 𝔭 - 1)) (fun _ _ => by positivity) sum, sum_image fun _ _ _ _ => congrArg Prod.fst, mul_sum]
  refine sum_le_sum fun 𝔭 m => ?_
  obtain ⟨near, high⟩ := h 𝔭 m
  rw [abs_le] at near
  have ge : 1 ≤ j 𝔭 := Nat.one_le_iff_ne_zero.2 fun e => by simp [e] at near; linarith
  have q : (0 : ℝ) < pnorm 𝔭 := mod_cast zero_lt_one.trans (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)
  have le : j 𝔭 * log (pnorm 𝔭) ≤ L + 1 := by linarith
  have : log (pnorm 𝔭) ≤ 8 * exp ((L + 1) / 8) :=
    (le_mul_of_one_le_left (log_natCast_nonneg _) (Nat.one_le_cast.2 ge)).trans (by linarith [add_one_le_exp ((L + 1) / 8)])
  rw [ite_eq_right (by grind), Nat.sub_add_cancel ge, Nat.cast_pow, rpow_def_of_pos (by positivity), log_pow, ← exp_neg]
  dsimp only
  grw [le, this, mul_left_comm, mul_assoc, ← exp_add, ← exp_add]
  exact le_of_eq (by congr 2; ring)

variable (Fr) in
noncomputable def nodeDegree (e : ℝ) (θ : Y → ℝ) (L : ℝ) (σ : Y) (v : DegOne F) : ℝ :=
  e * exp (-Y.pos σ) * (Close.weight v * classMean (fun y => Y.shift (Y.real L) θ (y * σ)) (Fr v))

variable (Y) in
theorem isCompact_positions (R : ℝ) : IsCompact {y : Y | |Y.pos y| ≤ R} :=
  (SupportedInSlab.compact (R := R) (φ := {y : Y | |Y.pos y| ≤ R}.indicator 1) fun _ l => by simpa using l).of_isClosed_subset
    (isClosed_le (by fun_prop) continuous_const) fun y m => subset_closure (by simpa using m)

variable (pos : ∀ v, Y.pos (Fr v) = log (pnorm v.1))
include pos

theorem eventually_means {b : Place F → ℝ} (h : Spreads Fr b 0) (le : ∀ v, |b v| ≤ B) {X : Type} [TopologicalSpace X] {K : Set X} (k : IsCompact K)
    {Φ : X → Y → ℝ} (c : Continuous ↿Φ) {R} (slab : ∀ x ∈ K, SupportedInSlab R (Φ x)) (p : 0 < ε) : ∀ᶠ L in atTop, ∀ x ∈ K, |mean Fr b (Y.shift (Y.real L) (Φ x))| ≤ ε := by
  refine k.induction_on (by simp) (fun _ _ l h => h.mono fun _ h x m => h x (l m)) (fun _ _ a b => (a.and b).mono fun _ h x m => m.elim (h.1 x) (h.2 x)) fun x m => ?_
  obtain ⟨δ, q, near⟩ := (mean_near pos le R (half_pos p)).exists_gt
  have each (x) : Continuous (Φ x) := c.uncurry_left x
  have close : ∀ᶠ u in 𝓝 x, ∀ y ∈ {y : Y | |Y.pos y| ≤ R}, |Φ u y - Φ x y| ≤ δ := (isCompact_positions Y R).eventually_forall_of_forall_eventually fun y _ =>
    ((c.sub (each x).snd').abs.tendsto' (x, y) 0 (abs_eq_zero.2 (sub_self _))).eventually_le_const q
  refine ⟨_, inter_mem_nhdsWithin K close, ?_⟩
  filter_upwards [near, (h (each x) (slab x m).compact).abs.eventually_le_const (u := ε / 2) (by simpa)] with L near small u mem
  have := near (each u) (each x) (slab u mem.1) (slab x m) fun y => (le_or_gt _ R).elim (mem.2 y) fun l => by simpa [slab u mem.1 y l, slab x m y l] using q.le
  linarith [(abs_sub_abs_le_abs_sub ..).trans this]

theorem eventually_real {b : Place F → ℝ} (h : Spreads Fr b 0) (le : ∀ v, |b v| ≤ B) (e : ℝ) (c : Continuous θ) {g : ℝ × ℝ → ℝ} (cont : Continuous g)
    (zero : ∀ t x, |t| ≤ 1 → 2 < |x| → g (t, x) = 0) (p : 0 < ε) : ∀ᶠ L in atTop, ∀ ⦃t σ⦄, |t| ≤ 1 → |Y.pos σ| ≤ 1 → ∀ s : Finset (DegOne F),
      (∀ v ∉ s, g (t, log (pnorm v.1) - L) = 0) → |∑ v ∈ s, nodeDegree Fr e θ L σ v * (b v * g (t, log (pnorm v.1) - L))| ≤ ε := by
  refine (eventually_means pos h le ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_positions Y 1)) (R := 2)
    (Φ := fun x y => e * exp (-Y.pos x.2) * g (x.1, Y.pos y) * θ (y * x.2)) (by fun_prop) (fun x m y l => by simp [zero _ _ (abs_le.2 m.1) l]) p).mono
      fun L h t σ x y s out => le_of_eq_of_le (congrArg _ ?_) (h (t, σ) ⟨abs_le.1 x, y⟩)
  refine (tsum_eq_sum (L := .unconditional _) fun v n => by simp [out v n]).symm.trans (tsum_congr fun v => ?_)
  have comm (y : Y) : y * σ * (Y.real L)⁻¹ = y * (Y.real L)⁻¹ * σ := by rw [mul_assoc, mul_assoc, ← Y.real_neg, Y.real_comm]
  have same (k : Y) : Y.pos (k * Fr v * k⁻¹ * (Y.real L)⁻¹) = log (pnorm v.1) - L := by simp [pos, sub_eq_add_neg]
  simp only [nodeDegree, classMean, GaussianFoundations.Flow.shift, comm, same, integral_const_mul, Close.weight]
  ring

theorem eventually_sum {b : Place F → ℂ} (re : Spreads Fr (b · |>.re) 0) (im : Spreads Fr (b · |>.im) 0) (hB : 0 ≤ B) (le : ∀ v, ‖b v‖ ≤ B) (e C : ℝ) (c : Continuous θ)
    {g : ℝ × ℝ → ℂ} (cont : Continuous g) (zero : ∀ t x, |t| ≤ 1 → 2 < |x| → g (t, x) = 0) (p : 0 < ε) : ∃ δ > 0, ∀ᶠ L in atTop, ∀ ⦃t σ⦄, |t| ≤ 1 → |Y.pos σ| ≤ 1 →
      ∀ (s : Finset (Place F)) (j : Place F → ℕ) (a : Place F → ℝ) (β : Place F → ℂ),
        (∀ 𝔭 ∈ s, ‖β 𝔭‖ ≤ B ∧ |j 𝔭 * log (pnorm 𝔭) - L| ≤ 1 ∧ |a 𝔭| ≤ C * exp (-L) * log (pnorm 𝔭)) →
        (∀ v : DegOne F, v.1 ∈ s → j v = 1 → β v = b v ∧ |a v - nodeDegree Fr e θ L σ v| ≤ δ * Close.weight v) →
        (∀ v : DegOne F, g (t, log (pnorm v.1) - L) ≠ 0 → v.1 ∈ s ∧ j v = 1) → ‖∑ 𝔭 ∈ s, a 𝔭 * (β 𝔭 * g (t, j 𝔭 * log (pnorm 𝔭) - L))‖ ≤ ε := by
  classical
  obtain ⟨G, hG, bound⟩ := ((isCompact_closedBall (0 : ℝ × ℝ) 1).image cont).isBounded.exists_pos_norm_le
  obtain ⟨M, total⟩ := exists_weights_le F
  have q : 0 < ε / 6 := by positivity
  obtain ⟨δ, hδ, first⟩ := exists_pos_mul_lt q (B * G * M)
  obtain ⟨κ, hκ, second⟩ := exists_pos_mul_lt q (B * G * |C|)
  have real {u : ℂ → ℝ} (k : Continuous u) (z : u 0 = 0) {b} (h : Spreads Fr b 0) (le : ∀ v, |b v| ≤ B) :=
    eventually_real pos h le e c (k.comp' cont) (fun t x a b => (congrArg u (zero t x a b)).trans z) q
  have x v := (Complex.abs_re_le_norm _).trans (le v)
  have y v := (Complex.abs_im_le_norm _).trans (le v)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [total, eventually_higher F hκ, real Complex.continuous_re rfl re x, real Complex.continuous_re rfl im y, real Complex.continuous_im rfl re x,
    real Complex.continuous_im rfl im y] with L total higher r₁ r₂ r₃ r₄ t σ ht hσ s j a β all one complete
  let u : Finset (DegOne F) := (s.filter (j · = 1)).subtype _
  have mem {v : DegOne F} : v ∈ u ↔ v.1 ∈ s ∧ j v = 1 := by simp [u]
  have size {𝔭} (m : 𝔭 ∈ s) (r : ℝ) : ‖r * (β 𝔭 * g (t, j 𝔭 * log (pnorm 𝔭) - L))‖ ≤ B * G * |r| := by
    grw [norm_mul, norm_mul, (all 𝔭 m).1, bound (g _) ⟨_, by simp [ht, (all 𝔭 m).2.1], rfl⟩, Complex.norm_real, mul_comm]; rfl
  have main : ‖∑ v ∈ u, nodeDegree Fr e θ L σ v * (b v * g (t, log (pnorm v.1) - L))‖ ≤ 4 * (ε / 6) := by
    have out (f : ℂ → ℝ) v (n : v ∉ u) := congrArg f (not_imp_comm.1 (complete v) (mt mem.2 n))
    grw [Complex.norm_le_abs_re_add_abs_im]
    simp only [Complex.re_sum, Complex.im_sum, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    simp only [Complex.mul_re, Complex.mul_im, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
    grw [abs_sub, abs_add_le]
    linarith [r₁ ht hσ u (out _), r₂ ht hσ u (out _), r₃ ht hσ u (out _), r₄ ht hσ u (out _)]
  have error : ‖∑ v ∈ u, (a v - nodeDegree Fr e θ L σ v : ℝ) * (β v * g (t, j v * log (pnorm v.1) - L))‖ ≤ ε / 6 := by
    refine (norm_sum_le_of_le (n := fun v => B * G * (δ * Close.weight v)) _ fun v m => ?_).trans ?_
    · grw [size (mem.1 m).1, (one v (mem.1 m).1 (mem.1 m).2).2]
    · grw [← mul_sum, ← mul_sum, total u fun v m => by simpa [(mem.1 m).2] using (all v (mem.1 m).1).2.1]; linarith
  have rest : ‖∑ 𝔭 ∈ s with ¬((pnorm 𝔭).Prime ∧ j 𝔭 = 1), a 𝔭 * (β 𝔭 * g (t, j 𝔭 * log (pnorm 𝔭) - L))‖ ≤ ε / 6 := by
    refine (norm_sum_le_of_le (n := fun 𝔭 => B * G * (|C| * (exp (-L) * log (pnorm 𝔭)))) _ fun 𝔭 m => ?_).trans ?_
    · have := log_natCast_nonneg (pnorm 𝔭)
      grw [size (mem_filter.1 m).1, (all 𝔭 (mem_filter.1 m).1).2.2, ← le_abs_self C, mul_assoc C]
    · grw [← mul_sum, ← mul_sum, higher _ j fun 𝔭 m => ⟨(all 𝔭 (mem_filter.1 m).1).2.1, (mem_filter.1 m).2⟩]; linarith
  refine le_of_eq_of_le (congrArg _ ?_) ((norm_add_le_of_le (norm_add_le_of_le main error) rest).trans (by linarith))
  rw [← sum_filter_add_sum_filter_not s fun 𝔭 => (pnorm 𝔭).Prime ∧ j 𝔭 = 1, ← sum_add_distrib, add_left_inj]
  refine (sum_nbij Subtype.val (fun v m => mem_filter.2 ⟨(mem.1 m).1, v.2, (mem.1 m).2⟩) Subtype.val_injective.injOn (fun 𝔭 m => ?_) fun v m => ?_).symm
  · have m := mem_filter.1 m; exact ⟨⟨𝔭, m.2.1⟩, mem.2 ⟨m.1, m.2.2⟩, rfl⟩
  · rw [(one v (mem.1 m).1 (mem.1 m).2).1, (mem.1 m).2, Nat.cast_one, one_mul, Complex.ofReal_sub]; ring

end FormsAsCovers.Summit.Near
