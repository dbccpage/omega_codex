import Gln.GaussianModel.SteinbergRankThree.Automorphic.Covers.LandauLemma
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Covers.Conductor
import Gln.GaussianModel.SteinbergRankThree.Automorphic.Covers.EulerFactors

noncomputable section

namespace SteinbergRankThree.Analysis.Covers

open NumberField Filter Topology Finset Real Module ComplexConjugate Automorphic Automorphic.Local Automorphic.Twists GaussianFoundations.Zeros.LFun
open Complex (I)

variable {F G : Type} [Field F] [NumberField F] [Group G] [TopologicalSpace G] [MeasurableSpace G] (W : Weil F G) {f χ : G → ℂ}

def height (ψ : Hecke F) (s : ℂ) : ℝ := log (cond ψ * (2 + |s.im|))

theorem half_le_height (ψ : Hecke F) (s) : 1 / 2 ≤ height ψ s :=
  le_trans (by linarith [log_two_gt_d9]) (log_le_log two_pos (by nlinarith [one_le_cond ψ, abs_nonneg s.im]))

theorem exp_height (ψ : Hecke F) (s) : exp (height ψ s) = cond ψ * (2 + |s.im|) := exp_log (by have := one_le_cond ψ; positivity)

theorem terms_le (h : IsChar 3 f) (k : IsChar 1 χ) (ξ) : ‖W.terms (f * χ) ξ‖ ≤ (3 * finrank ℚ F : ℕ) := by simpa using! W.norm_terms_le (h.mul k).norm_le ξ

theorem phase_sub (z w : ℂ) : ‖(Circle.exp (-2 * z.im) - Circle.exp (-2 * w.im) : ℂ)‖ ≤ 2 * ‖z - w‖ := by
  grw [← Complex.abs_im_le_norm (z - w), show 2 * |(z - w).im| = |-2 * z.im - -2 * w.im| by rw [← mul_sub]; simp]
  simpa [circleMap, dist_eq_norm, Complex.exp_neg] using (lipschitzWith_circleMap 0 1).dist_le_mul (-2 * z.im) (-2 * w.im)

theorem mean_congr {g h : Place F → ℝ} {m} {S : Finset (Place F)} (k : HasMean g m) (e : ∀ v ∉ S, g v = h v) : HasMean h m := by
  have lim := Tendsto.add k (tendsto_log_atTop.inv_tendsto_atTop.mul_const (∑ v ∈ S, log (pnorm v) / pnorm v * (h v - g v)))
  rw [zero_mul, add_zero] at lim
  refine lim.congr' ?_
  filter_upwards [S.eventually_all.2 fun v _ => eventually_ge_atTop (pnorm v : ℝ)] with x l
  rw [sum_subset (s₁ := S) (fun v m => mem_primes.2 (l v m)) fun v _ n => by simp [e v n]]
  simp [mul_sub]

variable [OpensMeasurableSpace G]

theorem finite_growth (h : IsChar 3 f) : ∃ A, ∀ {χ ψ Λ}, W.Matches χ ψ → ψ.Primitive → Completed (W.terms (f * χ)) (W.scale (f * χ)) 0 Λ →
    ∀ s z : ℂ, 1 / 4 ≤ z.re → ‖z - s‖ ≤ 4 → ‖finite (W.terms (f * χ)) (W.scale (f * χ)) Λ z‖ ≤ exp (A * height ψ s) := by
  obtain ⟨C, one, conv⟩ := convexity (3 * finrank ℚ F)
  obtain ⟨D, le⟩ := scale_le W h one_pos
  refine ⟨2 * C + (12 + 6 * |D|) + (600 * (3 * finrank ℚ F) : ℕ) * 5, fun {χ ψ Λ} m p c s z l near => ?_⟩
  have half := half_le_height ψ s
  have big := one_le_cond ψ
  have := abs_nonneg s.im
  grw [conv c (terms_le W h m.1) z l, add_mul, add_mul (2 * C), exp_add, exp_add, mul_assoc _ (5 : ℝ), exp_nat_mul]
  gcongr ?_ * exp ?_ * ?_ ^ _
  · grw [← add_one_le_exp]; nlinarith
  · have : log (cond ψ) ≤ height ψ s := log_le_log (by positivity) (by nlinarith)
    have k := le m p
    push_cast at k; nlinarith [le_abs_self D, abs_nonneg D]
  grw [show 5 * height ψ s = 4 * height ψ s + height ψ s by ring, exp_add, exp_height, ← add_one_le_exp, ← half, ← big]
  linarith [(abs_sub_abs_le_abs_sub z.im s.im).trans ((Complex.abs_im_le_norm _).trans near)]

theorem exists_series (h : IsChar 3 f) (mean : HasMean (fun v => ‖f (W.Fr v)‖ ^ 2) 1) (free : ∀ χ, IsChar 1 χ → W.poles (f * χ) = 0) :
    ∀ᶠ S : Finset (Place F) in atTop, ∃ A : Series S, A.IsCover ∧ ∀ v ∉ S, ∀ k : ℕ, f (W.Fr v ^ k) = ∑ i, A.α v i ^ k := by
  classical
  obtain ⟨b, three, sum, unram, large⟩ := exists_traces W h
  filter_upwards [eventually_outside large] with S large
  obtain ⟨α, zero, unit, roots⟩ : ∃ α : Place F → Fin 3 → ℂ,
      (∀ v ∈ S, α v = 0) ∧ (∀ v ∉ S, ∀ i, ‖α v i‖ = 1) ∧ ∀ v ∉ S, ∀ k : ℕ, f (W.Fr v ^ k) = ∑ i, α v i ^ k := by
    choose α unit roots using exists_roots h
    exact ⟨fun v => if v ∈ S then 0 else α (W.Fr v), by simp +contextual [unit, roots]⟩
  have one (v i) : ‖α v i‖ ≤ 1 := by by_cases m : v ∈ S <;> simp [zero, unit, m]
  obtain ⟨χ, m⟩ : ∃ χ : Hecke F → G → ℂ, ∀ ψ, W.Matches (χ ψ) ψ := Classical.skolem.1 W.hecke
  let a ψ := W.terms (f * χ ψ)
  let r ψ := W.scale (f * χ ψ)
  let E ψ := part S (b (χ ψ))
  let H ψ s := arch k0 (a ψ) s + E ψ s
  have ex (ψ) : ∃ Λ, Completed (a ψ) (r ψ) 0 Λ := free _ (m ψ).1 ▸ W.completed (h.mul (m ψ).1)
  choose Λ c using ex
  choose ε norm symm using fun ψ => (c ψ).symm
  have le (ψ) : ∀ ξ, ‖a ψ ξ‖ ≤ _ := terms_le W h (m ψ).1
  have first := three isChar_one
  replace three (ψ) := three (m ψ).1
  obtain ⟨A, growth⟩ := finite_growth W h
  obtain ⟨C, pos, small⟩ := exists_part_le S
  generalize 3 * finrank ℚ F = d at le
  refine ⟨{
    α, zero
    unitary v n := ⟨by simp [unit v n], by simp [Complex.inv_eq_conj (unit v n _)]⟩
    le := ⟨0, by simpa using one⟩
    L ψ s := finite (a ψ) (r ψ) (Λ ψ) s / Complex.exp (E ψ s)
    holomorphic {ψ} _ s p := ((differentiable_finite (c ψ) (le ψ) p).div (differentiable_part S (three ψ) p).cexp (Complex.exp_ne_zero _)).differentiableWithinAt
    hasSum := ⟨1, fun ψ p s l => ?series⟩
    bound := ⟨⌈A + 2 * C⌉₊, fun ψ p s l => ?bound⟩
    ε ψ := ⟨ε ψ, mem_sphere_zero_iff_norm.2 (norm ψ)⟩
    κ ψ := 2 * r ψ
    γ ψ t := Circle.exp (-2 * (H ψ (1 / 2 + t * I)).im)
    equation {ψ} t _ := ?equation
    κ_le δ p := (scale_le W h p).imp fun _ k ψ p => le_trans (by grw [← le_abs_self]) (k (m ψ) p)
    κ_near B δ p := (scale_near W h S B p).mono fun _ k ψ => k (m ψ)
    lipschitz δ p := ⟨2 * (64 * d + 4 * C), fun ψ _ t u => ?lipschitz⟩
    equicontinuous B η p := ?near }, ⟨unit, ?mean, fun {ψ s} _ _ z => (c ψ).riemann s (by simpa [finite] using z), ?positive⟩, roots⟩
  case series =>
    rw [finite_eq (c ψ) l, ← Complex.exp_sub]
    refine hasSum_roots one l (((Curve.hasSum_powers (three ψ) (sum (m ψ).1) l).sub
      (norm_part_le (S := S) (le_exponent (three ψ)) (by linarith)).1.hasSum).congr_fun fun ⟨v, k⟩ => ?_)
    by_cases n : v ∈ S
    · simp [n, zero]
    · simp [n, large v n (m ψ) p, roots]
  case bound =>
    grw [norm_div, growth (m ψ) p (c ψ) s s (by linarith) (by simp), Complex.norm_exp, ← exp_sub, ← exp_height, ← exp_nat_mul, exp_le_exp]
    nlinarith [half_le_height ψ s, Nat.le_ceil (A + 2 * C), neg_le_of_abs_le ((Complex.abs_re_le_norm (E ψ s)).trans (small (three ψ) s l).1)]
  case equation =>
    have e := symm ψ (1 / 2 + t * I)
    rw [show 1 - conj (1 / 2 + t * I) = 1 / 2 + t * I by simp [map_ofNat]; ring] at e
    change _ = ε ψ * Complex.exp _ * Complex.exp _ * _
    simp only [finite, div_div, ← Complex.exp_add, map_div₀ _ (Λ ψ _), ← Complex.exp_conj]
    rw [← mul_div_assoc, div_eq_div_iff (Complex.exp_ne_zero _) (Complex.exp_ne_zero _), mul_right_comm _ _ (conj _), mul_right_comm (ε ψ), ← e]
    simp only [mul_assoc (Λ ψ _), ← Complex.exp_add]
    congr 2; apply Complex.ext <;> simp [H, map_ofNat]; ring
  case lipschitz =>
    have key := ((convex_halfSpace_re_ge (1 / 2)).inter (convex_closedBall 1 (1 + |t| + |u|))).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := H ψ) (x := 1 / 2 + u * I) (y := 1 / 2 + t * I) (C := (64 * d + 4 * C) * (1 + |t| + |u|))
      (fun s i => have p := one_half_pos.trans_le i.1.out
        ((hasDerivAt_archimedean_k0 (c ψ).measurable (le ψ) p).add (differentiable_part S (three ψ) p).hasDerivAt).hasDerivWithinAt) fun s i => by
        have := norm_arch_one_sub_le (s := s) (z := 1) (c ψ).measurable (le ψ) (by linarith [i.1.out]) (by norm_num)
        rw [show arch k1 (a ψ) 1 = 0 by simp [arch, k1], sub_zero] at this
        grw [norm_add_le, this, mem_closedBall_iff_norm.1 i.2, (small (three ψ) s i.1).2]
        linarith [show 0 ≤ C * (|t| + |u|) by positivity]
    have near (t : ℝ) : dist (1 / 2 + t * I) 1 ≤ 1 + |t| := by grw [dist_eq_norm, add_sub_right_comm, norm_add_le]; norm_num
    grw [phase_sub, key ⟨by simp, (near u).trans (by simp)⟩ ⟨by simp, (near t).trans (by simp)⟩, ← log_nonneg (one_le_archSize ψ 0),
      add_sub_add_left_eq_sub, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real]
    simp [mul_assoc]
  case near =>
    obtain ⟨δ, pos, inf, fin⟩ := ((norm_archimedeanFactor_sub_le d B (4 * finrank ℚ F) (div_pos p four_pos)).and (part_near S (div_pos p four_pos))).exists_gt
    refine ⟨δ, pos, fun Q ψ φ i j freq val t l => ?_⟩
    grw [phase_sub, show H ψ _ - H φ _ = _ from add_sub_add_comm .., norm_add_le,
      inf _ _ (c ψ).measurable (c φ).measurable (le ψ) (le φ) (terms_near h (m ψ) (m φ) (i.even.trans j.even.symm) pos freq) t l,
      fin (three ψ) (three φ) (fun x k => ?_) _ (by norm_num)]
    · linarith
    have one {ψ} (i : InFamily S B Q ψ) := (ψ.norm_eq _ x.1.ne_bot (isCoprime_place.2 (i.coprime _ k))).le
    grw [unram (m ψ) i.primitive x (i.coprime _ k), unram (m φ) j.primitive x (j.coprime _ k), ← mul_sub, norm_mul, values, values,
      norm_pow_sub_pow (one i) (one j), val _ k, first, mul_assoc, Nat.cast_ofNat]
  case mean => exact mean_congr (S := S) mean fun v n => congrArg (‖·‖ ^ 2) (by simpa using! roots v n 1)
  refine ⟨832 * (A + 2 * (2051 * d + 1)) + 8 * C, fun ψ p s l => ?_⟩
  have q := one_half_pos.trans l
  dsimp only
  rw [← height, logDeriv_div_exp (differentiable_finite (c ψ) (le ψ) q) (div_ne_zero (fun z => l.ne' ((c ψ).riemann s z)) (Complex.exp_ne_zero _))
    (differentiable_part S (three ψ) q).hasDerivAt, Complex.sub_re]
  nlinarith [finite_positive (c ψ) (le ψ) l (growth (m ψ) p (c ψ) s), (Complex.re_le_norm _).trans (small (three ψ) s l.le).2, half_le_height ψ s,
    d.cast_nonneg (α := ℝ)]

end SteinbergRankThree.Analysis.Covers
