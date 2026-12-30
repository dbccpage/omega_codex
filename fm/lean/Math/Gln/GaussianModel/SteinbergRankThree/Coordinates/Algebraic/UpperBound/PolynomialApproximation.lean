import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.Weight
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.Theta.FibrePolynomial
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Independence

noncomputable section

namespace SteinbergRankThree.Coordinates.Theta.Upper
open Filter Topology Maass Half Real
open scoped NNReal

variable [Datum] {σ : Scale} {𝕜 : Coef} {B w₀ w w' : ℝ} {m : ℕ}

theorem exists_pow_le_exp (n : ℕ) {a : ℝ} (p : 0 < a) : ∃ c > 0, ∀ k : ℕ, (k + 2 : ℝ) ^ n ≤ c * exp (k / a) := by
  refine ⟨a ^ n * n.factorial * exp (2 / a), by positivity, fun k => ?_⟩
  have := pow_div_factorial_le_exp ((k + 2) / a) (by positivity) n
  rw [div_pow, div_div, div_le_iff₀' (by positivity), add_div, exp_add] at this
  linarith

theorem size_sub_truncateBinomials_le {z : Fin 3 → Cl} (h : HasBoundedDistortion z B) {f : Pol Cl} {c d' u r R M Δ : ℝ} (p : 0 ≤ r) (l : r ≤ R) (far : B * R ≤ ℓ ^ m)
    (hc : ∀ k : ℕ, (k + 2 : ℝ) ^ (slack B * 3) ≤ c * exp (k / ℓ ^ (3 * m))) (hΔ : potential z R - potential z r = Δ) (two : 2 ≤ Δ)
    (g : ∀ ρ : Fin 3 → ℝ, (∀ j, ρ j = r ∨ ρ j = R) → size z m ρ f ≤ M * exp (u * ∑ j, potential z (ρ j))) :
    size z m (fun _ => r) (f - truncateBinomials z m d' f) ≤ c ^ 2 * M * exp (3 * u * potential z r + u * Δ - d' / ℓ ^ (3 * m) * (Δ - 2)) := by
  obtain ⟨d, b⟩ := exists_mem_below f
  have pM : 0 ≤ M := nonneg_of_mul_nonneg_left (size_nonneg.trans (g (fun _ => r) fun _ => .inl rfl)) (exp_pos _)
  have pc : 0 ≤ c := nonneg_of_mul_nonneg_left (le_trans (by positivity) (hc 0)) (exp_pos _)
  have : f - truncateBinomials z m d' f = ∑ k : Fin 3 → Fin ⌈(d : ℝ)⌉₊, coef₃ z m (k ·) f • (binom₃ z m (k ·) - truncateBinomials z m d' (binom₃ z m (k ·))) := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← map_smul (truncateBinomials z m d'), ← map_sum (truncateBinomials z m d'), ← truncateBinomials_apply, h.truncateBinomials_eq b]
  rw [this]
  refine size_sum_le (by positivity) fun k _ => ?_
  obtain ⟨j, most⟩ := Finite.exists_max fun j => (k j : ℝ)
  obtain low | high := lt_or_ge (k j : ℝ) d'
  · rw [h.truncateBinomials_eq (binom₃_mem_below fun i => (most i).trans_lt low), sub_self, smul_zero, size_zero]; positivity
  rw [h.truncateBinomials_binom₃ (k := (k ·)) high, sub_zero, size_smul]
  let ρ : Fin 3 → ℝ := fun i => if i = j then R else r
  have e (i) : ρ i = r ∨ ρ i = R := (ite_eq_or_eq ..).symm
  have sum (t : Fin 3 → ℝ) : ∑ i, t i * potential z (ρ i) = ∑ i, t i * potential z r + t j * Δ := by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib, Fintype.sum_eq_single j fun i n => by simp [ρ, n]]; simp [ρ, mul_sub, ← hΔ]
  have one := sum 1
  simp only [Pi.one_apply, one_mul, Fin.sum_const] at one
  have pB := h.pos
  have co := h.norm_coef₃_le (m := m) (ρ := ρ) (fun i => by obtain e | e := e i <;> rw [e]; exacts [p, p.trans l])
    (fun i => by obtain e | e := e i <;> rw [e] <;> nlinarith) (k ·) f
  grw [g ρ e, sum, one, ← le_div_iff₀ (exp_pos _)] at co
  have po : ∏ j, (k j + 2 : ℝ) ^ slack B ≤ c * exp (k j / ℓ ^ (3 * m)) := by
    grw [← hc, pow_mul, ← Fin.prod_const 3]; exact Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by grw [most i]
  have := sub_nonneg.2 two
  grw [h.size_binom₃_le fun _ => p, co, po, po, high]
  simp only [mul_add, mul_sub, mul_two, exp_sub, exp_add, nsmul_eq_mul, Nat.cast_ofNat]
  exact le_of_eq (by field_simp)

open MvPolynomial in
theorem gauss_le_of_eval {c : Fin 3 → Cl} {f : Pol Cl} {B : ℝ≥0} (h : ∀ ζ : Fin 3 → Cl, (∀ j, ‖ζ j‖ ≤ ‖c j‖) → ‖f.eval ζ‖₊ ≤ B) :
    gauss (‖c ·‖) f ≤ B := (gauss_le_iff fun _ => norm_nonneg _).2 fun n => by
  have := cauchy_of_sums (r := 1) (F := MvPowerSeries.rescale c f) (fun ζ m => ⟨_, by
    rw [eval_eq']
    convert hasSum_sum_of_ne_finset_zero (L := .unconditional _) (s := f.support) (f := fun d => f.coeff d * ∏ i, (c * ζ) i ^ d i) (by simp +contextual)
    simp [Sums, mul_pow, Finset.prod_mul_distrib, mul_assoc, mul_left_comm],
    h (c * ζ) fun j => (norm_mul ..).trans_le (mul_le_of_le_one_right (norm_nonneg _) (m j))⟩) n
  simpa [mul_comm] using NNReal.coe_le_coe.2 this

theorem hasBoundedDistortion_of_region {z : Hs} {ρ} (h : z ∈ region Hs ρ) : HasBoundedDistortion z.vec (ℓ ^ ρ) := (hasBoundedDistortion_height z).mono (mem_region_iff_height.1 h)

theorem weight_le (p : 0 ≤ w) (i : σ) (x) (z : Hs) {ζ : Fin 3 → Cl} {ρ : Fin 3 → ℝ} (l : ∀ j, ‖ζ j‖ ≤ ρ j) :
    weight w₀ w i x (z, ζ) ≤ weight w₀ w i x (z, 0) * exp (w * σ.N i * ∑ j, potential z.vec (ρ j)) := by
  simp only [weight, NNReal.coe_mul, coe_toNNReal _ (exp_nonneg _)]
  grw [← growth_nonneg (z, 0), mul_zero, exp_zero, mul_one, growth]
  have near (j) := (hasBoundedDistortion_height z).potential_mono (b := ρ j)
    ((Metric.infDist_le_dist_of_mem (x := ζ j) (Set.mem_range_self (f := z.form) 0)).trans (by simpa using l j))
  grw [Finset.sum_le_sum fun j _ => near j]

theorem size_fibrePol_le (p : 0 ≤ w) {i : σ} {x f z R₀ R} (h : f ∈ Sec 𝕜 (region AffineLeaf R) (weight w₀ w i x)) (k : z ∈ region Hs R₀) (l : R₀ + m ≤ R)
    {ρ : Fin 3 → ℝ} (r : ∀ j, ∃ k ≤ R, ρ j = ℓ ^ k) :
    size z.vec m ρ (fibrePol f z) ≤ weight w₀ w i x (z, 0) * exp (w * σ.N i * ∑ j, potential z.vec (ρ j)) := size_le_iff_gauss.2 fun a c => by
  choose n le e using r
  have one := (Bop.one_lt).le
  have : ρ = fun j => ‖(ℓ : Cl)⁻¹ ^ n j‖ := by ext; simp [e]
  conv_lhs => rw [this]
  refine gauss_le_of_eval (B := ⟨_, by positivity⟩) fun ζ b => ?_
  replace b (j) : ‖ζ j‖ ≤ ρ j := this ▸ b j
  rw [eval_shifted, add_comm, eval_fibrePol h.1]
  refine (h.2 (slide a (z, ζ)) (mem_region_aff.2 ⟨region_mono (by omega) k, pi_nnnorm_le_iff.2 fun j => ?_⟩)).trans
    (by rw [weight_slide]; exact weight_le p i x z b)
  refine (IsUltrametricDist.norm_add_le_max (dot z.vec (a j)) (ζ j)).trans (max_le (c := (ℓ : ℝ) ^ R) ?_ (by grw [b, e, le]))
  grw [(hasBoundedDistortion_of_region k _).1, mem_rowBall_iff_norm_le.1 (c j), ← pow_add, l]

variable (σ) in
theorem exists_coef_le (p : 0 ≤ w) (w₀ w' x R₀) : ∃ C, ∀ m, ∀ R ≥ R₀ + m, ∀ᶠ i in σ.𝒰, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region AffineLeaf R) (weight w₀ w i x),
    ∀ k : Idx (fun _ => m) w' i, ∀ z ∈ region Hs R₀, ‖coef₃ z.vec m (k ·) (fibrePol f z)‖ ≤ exp (C * σ.N i) := by
  obtain ⟨t, bd⟩ := (isMetric_weight (σ := σ) w₀ w).le R₀ x
  refine ⟨1 + (log ℓ * t + w * (3 * (ℓ ^ R₀) ^ 3)), fun m R l => ?_⟩
  filter_upwards [bd, ((((Scale.Poly.const ⌈w'⌉₊).mul (.mul .N (.const (ℓ ^ (3 * m))))).add (.const 2)).pow (3 * slack (ℓ ^ R₀))).le_exp one_pos]
    with i bd poly 𝕜 f h k z r
  have d := hasBoundedDistortion_of_region r
  push_cast at poly
  have deg (j) : (k j : ℝ) ≤ ⌈w'⌉₊ * (σ.N i * ℓ ^ (3 * m)) := (Nat.lt_ceil.1 (k j).2).le.trans (by grw [← Nat.le_ceil]; simp [unitDeg])
  have sz := (size_mono le_rfl zero_le_one).trans (size_fibrePol_le (ρ := 1) p h r l fun _ => ⟨0, by simp⟩)
  refine (d.norm_coef₃_le_size deg _).trans ?_
  have := size_nonneg (z := z.vec) (m := m) (ρ := 0) (f := fibrePol f z)
  grw [poly, sz, bd (z, 0) (mem_region_aff.2 ⟨r, by simp⟩)]
  simp only [Pi.one_apply, Fin.sum_const, nsmul_eq_mul]
  grw [d.potential_le zero_le_one, Lam.size_eq_exp, ← exp_add, ← exp_add]
  exact le_of_eq (by ring_nf)

variable (σ) in
theorem eventually_size_sub_truncateBinomials_le (p : 0 ≤ w) (l : w < w') (w₀ x R₀) (M : ℝ) :
    ∀ᶠ m in atTop, ∀ᶠ R in atTop, ∀ᶠ i in σ.𝒰, ∀ 𝕜, ∀ f ∈ Sec 𝕜 (region AffineLeaf R) (weight w₀ w i x), ∀ z ∈ region Hs R₀,
      size z.vec m 1 (fibrePol f z - truncateBinomials z.vec m (w' * unitDeg (fun _ => m) i) (fibrePol f z)) ≤ exp (M * σ.N i) := by
  obtain ⟨t, bd⟩ := (isMetric_weight (σ := σ) w₀ w).le R₀ x
  have one : (1 : ℝ) < ℓ := Bop.one_lt
  have lim := tendsto_pow_atTop_atTop_of_one_lt one
  have gap := Tendsto.atTop_add (((tendsto_pow_atTop (α := ℝ) three_ne_zero).comp (lim.atTop_div_const (r := (ℓ * ℓ ^ R₀ : ℝ)) (by positivity))).atTop_div_const
    three_pos) (tendsto_const_nhds (x := -((ℓ : ℝ) ^ R₀ * 1) ^ 3))
  obtain ⟨k, two, large⟩ := ((gap.eventually_ge_atTop 2).and
    ((gap.const_mul_atTop (sub_pos.2 l)).eventually_ge_atTop (1 + log ℓ * t + 3 * w * ((ℓ : ℝ) ^ R₀ * 1) ^ 3 + 2 * w' - M))).exists
  simp only [Function.comp_apply] at two large
  filter_upwards [lim.eventually_ge_atTop (ℓ ^ R₀ * ℓ ^ k)] with m far
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop (R₀ + m)] with R lk lm
  obtain ⟨c, pc, hc⟩ := exists_pow_le_exp (slack (ℓ ^ R₀) * 3) (a := ℓ ^ (3 * m)) (by positivity)
  filter_upwards [bd, (tendsto_exp_atTop.comp σ.tendsto_cast).eventually_ge_atTop (c ^ 2)] with i bd (poly : _ ≤ exp _) 𝕜 f h z r
  have d := hasBoundedDistortion_of_region r
  have a := d.potential_le zero_le_one
  have b := d.le_potential (ρ := ℓ ^ k) (by positivity)
  refine (size_sub_truncateBinomials_le d zero_le_one (one_le_pow₀ one.le) far hc rfl (by linarith) fun ρ e =>
    size_fibrePol_le p h r lm fun j => (e j).elim (fun e => ⟨0, by simpa⟩) fun e => ⟨k, lk, e⟩).trans ?_
  grw [poly, bd (z, 0) (mem_region_aff.2 ⟨r, by simp⟩), Lam.size_eq_exp, ← exp_add, ← exp_add, exp_le_exp,
    show w' * unitDeg (fun _ => m) i / ℓ ^ (3 * m) = w' * σ.N i by simp [unitDeg]; field_simp]
  have := sub_pos.2 l
  linear_combination (σ.N i : ℝ) * (large + (w' - w) * (a + b) + 3 * w * a)

end SteinbergRankThree.Coordinates.Theta.Upper
