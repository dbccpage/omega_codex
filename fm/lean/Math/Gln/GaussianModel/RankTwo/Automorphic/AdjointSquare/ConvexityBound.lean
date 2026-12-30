import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.AnalyticConductor
import Gln.GaussianModel.Foundations.Hecke.LFunctions.VerticalIntegrals

noncomputable section
namespace Automorphic.Adjoint
open NumberField Set Filter Topology MeasureTheory ComplexConjugate Twists GaussianFoundations.HeckeCharacters₂ Complex
open scoped Real
variable {f g : ℂ → ℂ} {a b a' b' σ d ε : ℝ}

theorem exists_glue (h : Tame f a b') (k : Tame g a' b) (lt : a' < b') (eq : ∀ s : ℂ, s.re ∈ Icc a' b' → f s = g s) :
    ∃ U, Tame U a b ∧ (∀ s : ℂ, s.re ≤ b' → U s = f s) ∧ ∀ s : ℂ, a' ≤ s.re → U s = g s := by
  obtain ⟨U, l, r⟩ : ∃ U : ℂ → ℂ, (∀ s : ℂ, s.re ≤ b' → U s = f s) ∧ ∀ s : ℂ, a' ≤ s.re → U s = g s :=
    ⟨fun s => if s.re ≤ b' then f s else g s, by grind⟩
  refine ⟨U, ⟨differentiableOn_of_locally_differentiableOn fun s _ => ?_, (h.eventually.and k.eventually).exists.imp fun C ⟨p, q⟩ s m => ?_⟩, l, r⟩
  · rcases lt.gt_or_lt s.re with o | o
    · exact ⟨_, isOpen_re a', o, (k.1.congr fun s m => r s m.1).mono fun s m => ⟨m.2.le, m.1.2⟩⟩
    · exact ⟨_, isOpen_lt continuous_re continuous_const, o, (h.1.congr fun s m => l s m.2).mono fun s m => ⟨m.1.1, m.2.le⟩⟩
  · rcases lt.gt_or_lt s.re with o | o
    exacts [r s o.le ▸ q s ⟨o.le, m.2⟩, l s o.le ▸ p s ⟨m.1, o.le⟩]

theorem gauss_le (k : ℕ) (t : ℝ) : (1 + |t|) ^ k * rexp (-t ^ 2) ≤ rexp (k ^ 2) := by
  grw [add_comm, Real.add_one_le_exp |t|, ← Real.exp_nat_mul, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by nlinarith [sq_abs t, sq_nonneg (k - |t|)])

theorem gauss_shift (le : a ≤ b) (n : ℕ) : ∃ K, ∀ H B, Slow H a b → (∀ t : ℝ, ‖H (b + t * I)‖ ≤ B * (1 + |t|) ^ n) →
    Integrable (fun t : ℝ => (H (a + t * I)).re * rexp (-t ^ 2)) ∧ ∫ t : ℝ, (H (a + t * I)).re * rexp (-t ^ 2) ≤ B * K := by
  have gauss (s : ℂ) : ‖exp ((s - a) ^ 2)‖ = rexp ((s.re - a) ^ 2) * rexp (-s.im ^ 2) := by simp [norm_exp, ← Real.exp_add, sq, sub_eq_add_neg]
  have int : Integrable fun t : ℝ => (1 + |t|) ^ n * rexp (-t ^ 2) :=
    (integrable_inv_one_add_sq.const_mul (rexp ((n + 2 : ℕ) ^ 2))).mono' (by fun_prop) (.of_forall fun t => by
      grw [Real.norm_of_nonneg (by positivity), le_mul_inv_iff₀ (by positivity), ← gauss_le _ t, pow_add, mul_right_comm]
      gcongr; nlinarith [sq_abs t, abs_nonneg t])
  refine ⟨∫ t : ℝ, rexp ((b - a) ^ 2) * ((1 + |t|) ^ n * rexp (-t ^ 2)), fun H B ⟨d, M, p, k, bound⟩ far => ?_⟩
  have thin : Thin (fun s => H s * exp ((s - a) ^ 2)) a b := ⟨d.mul (by fun_prop), M * rexp ((b - a) ^ 2) * rexp ((k + 2 : ℕ) ^ 2), 0, fun s m _ => by
    have := sub_nonneg.2 m.1
    grw [norm_mul, gauss, bound s m, m.2, ← gauss_le _ s.im, Real.rpow_le_rpow_of_exponent_le (z := 2) (by simp) (by norm_num), Real.rpow_two]
    exact le_of_eq (by ring)⟩
  have eq (t : ℝ) : (H (a + t * I)).re * rexp (-t ^ 2) = RCLike.re (H (a + t * I) * exp ((a + t * I - a) ^ 2)) := by
    rw [← re_mul_ofReal]; simp [mul_pow]
  have i := thin.integrable (left_mem_Icc.2 le)
  have shift := (div_left_inj' (by simp)).1 (thin.shift le 0)
  simp only [eq, ofReal_zero, mul_zero, exp_zero, one_mul] at shift ⊢
  refine ⟨i.re, ?_⟩
  grw [integral_re i, RCLike.re_le_norm, shift, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((int.const_mul _).const_mul _) (.of_forall fun t => ?_)
  grw [norm_mul, far, gauss]; simp; exact le_of_eq (by ring)

theorem sq_le_re {p m γ y : ℂ} {A Y : ℝ} (eq : conj p * conj m = γ * m) (a : ‖p‖ ≤ A) (b : ‖γ‖ ≤ A) (c : ‖y‖ ≤ Y) :
    ‖p * m‖ ^ 2 / 2 ≤ (γ * p * ((m - y) * (m - y))).re + 3 * A ^ 2 * Y ^ 2 := by
  have e : (‖p * m‖ ^ 2 : ℝ) = γ * p * ((m - y) * (m - y)) + γ * y * (2 * (p * m) - p * y) := by
    rw [ofReal_pow, ← conj_mul', map_mul, eq]; ring
  have l := (re_le_norm _).trans (norm_mul_le_of_le (norm_mul_le_of_le b c) (norm_sub_le_of_le (norm_mul_le 2 (p * m)) (norm_mul_le_of_le a c)))
  replace e := congr(re $e)
  rw [ofReal_re, add_re] at e; rw [norm_ofNat] at l
  nlinarith [sq_nonneg (‖p * m‖ - 2 * A * Y)]

theorem Harmless.slow {X : Type} {P : X → ℂ → ℂ} (h : Harmless P) (x) (p : 0 < a) : Slow (P x) a b := let ⟨C, l⟩ := h.le
  ⟨(h.1 x).mono fun _ m => p.trans_le m.1, |C|, abs_nonneg _, 0, fun s m => by grw [l x s (p.trans_le m.1)]; simp [le_abs_self]⟩

theorem slow_sub : Slow f a b → Slow g a b → Slow (fun s => f s - g s) a b := fun ⟨d, M, _, i, e⟩ ⟨d', N, _, j, e'⟩ =>
  ⟨d.sub d', M + N, by positivity, i + j, fun s m => by grw [norm_sub_le, e s m, e' s m, add_mul]; gcongr <;> simp⟩

namespace Continuation
variable {F : Type} [Field F] [NumberField F] {c : Ideal (𝓞 F) → ℂ} {j : ℕ} (C : Continuation c j)

theorem far_le (l : 1 < σ) : ∃ K, ∀ ψ (s : ℂ), σ ≤ s.re → ‖C.M ψ s‖ ≤ K := (twisted_le C.moment l).imp fun K h ψ s u => by
  grw [C.eq ψ (l.trans_le u), norm_mul, damping_le j (by simp; linarith), one_mul, h _ s u]

theorem convex (l : 3 < d) : ∀ᶠ δ in 𝓝[>] 0, ∃ K, ∀ ψ (s : ℂ), s.re ∈ Icc δ (1 + δ) →
    ‖C.M ψ s‖ ≤ K * rexp (-d / 2 * size ψ.1 s.im * (s.re - (1 + δ))) := by
  obtain ⟨P, good, K, h⟩ := C.delay d l 1 one_pos
  obtain ⟨A, le⟩ := good.le
  filter_upwards [good.ge.filter_mono le_sup_left, Ioo_mem_nhdsGT (by simp : (0 : ℝ) < 1 / 3)] with δ ⟨c, pos, ge⟩ ⟨p, u⟩
  obtain ⟨B, far⟩ := C.far_le (lt_add_of_pos_right 1 p)
  have steady := (steady_size (X := Prim F) Subtype.val).mul (-d / 2)
  obtain ⟨K₁, lines⟩ := steady.lines (a := -δ) (b := 1 + δ) (by linarith) (1 + δ) (max (K * B) (A * B))
  refine (steady.lines (lt_one_add δ) (1 + δ) (max (K₁ / c) B)).imp fun _ again ψ => again ψ _ (C.tame ψ p) fun s o => ?_
  obtain o | o := o.symm
  · simp [o, far ψ s o.ge]
  obtain ⟨γ, diff, bound, eq⟩ := h ψ
  have tame := (Tame.of_slow (slow_of_size ψ.1 (C := K) diff (fun x => d * (x - 1 / 2)) (by fun_prop) fun s m =>
    (bound s m).trans_eq (by ring_nf))).mul (C.tame ψ one_half_pos)
  rw [Nat.cast_one] at tame bound
  obtain ⟨U, t, left, right⟩ := exists_glue (a := -δ) (b := 1 + δ) (tame_mirror (tame.mono (by linarith) (by linarith)) fun s m =>
      tame.1.differentiableAt (continuous_re.continuousAt.preimage_mem_nhds (Icc_mem_nhds (by linarith [m.1]) (by linarith [m.2]))))
    ((Tame.of_slow (good.slow ψ p)).mul (C.tame ψ p)) u fun s m => by
      rw [mirror, ← eq _ (by simp; constructor <;> linarith [m.1, m.2])]; simp [mirror]
  grw [← le_max_left, div_mul_eq_mul_div K₁, le_div_iff₀' pos, ge ψ s o, ← norm_mul, ← right s o.ge]
  refine lines ψ U t ?_ s ⟨by linarith, by linarith⟩
  rintro s (o | o)
  · grw [left s (by linarith), norm_mirror, ← le_max_left]
    refine (norm_mul_le_of_le (bound _ (by simp; constructor <;> linarith)) (far _ _ (by simp [o]))).trans_eq ?_
    simp [o]; ring_nf
  · grw [right s (by linarith), norm_mul_le_of_le (le ψ s (by linarith)) (far ψ s o.ge)]; simp [o]

theorem convexity (p : 0 < ε) : ∃ K ≥ 0, ∀ ψ (s : ℂ), ε ≤ s.re → ‖C.M ψ s‖ ≤ K * rexp (size ψ.1 s.im * (3 / 2 * max (1 - s.re) 0 + ε)) := by
  obtain ⟨δ, ⟨K, near⟩, l, u⟩ := ((C.convex (lt_add_of_pos_right 3 p)).and (Ioo_mem_nhdsGT (div_pos p three_pos))).exists
  obtain ⟨B, far⟩ := C.far_le (lt_add_of_pos_right 1 l)
  refine ⟨max (max K B) 0, by simp, fun ψ s m => ?_⟩
  have z := size_nonneg ψ.1 s.im
  rcases le_total s.re (1 + δ) with o | o
  · grw [near ψ s ⟨by linarith, o⟩]; gcongr ?_ * rexp ?_; simp
    have : (3 + ε) / 2 * (1 + δ - s.re) ≤ 3 / 2 * max (1 - s.re) 0 + ε := by nlinarith [le_max_left (1 - s.re) 0]
    nlinarith
  · grw [far ψ s o, ← Real.one_le_exp (by positivity)]; simp

theorem slow (ψ) (p : 0 < a) : Slow (C.M ψ) a b := let ⟨_, _, h⟩ := C.convexity p
  slow_of_size ψ.1 (C.tame ψ p).1 (fun x => 3 / 2 * max (1 - x) 0 + a) (by fun_prop) fun s m => h ψ s m.1

theorem continuous_line (h : DifferentiableOn ℂ f (re ⁻¹' Icc a b)) (l : a ≤ b) : Continuous fun t : ℝ => f (a + t * I) :=
  h.continuousOn.comp_continuous (by fun_prop) (by simpa)

theorem second (p : 0 < ε) : ∃ (K : ℝ) (N : ℕ), ∀ ψ : Prim F, ∀ Z ≥ (ψ.1.𝔪.absNorm : ℝ) ^ (3 / 2 + ε),
    ∫ t : ℝ in -1..1, ‖C.M ψ (1 / 2 + t * I)‖ ^ 2 ≤ K * archSize ψ.1 0 ^ N *
      (1 + ∫ t : ℝ, ‖∑ 𝔫 ∈ ideals F Z, c 𝔫 * ψ.1.χ 𝔫 / (𝔫.absNorm : ℂ) ^ (1 / 2 + t * I)‖ ^ 2 * rexp (-t ^ 2)) := by
  obtain ⟨k, big⟩ := exists_nat_ge (3 / ε + 2)
  have two : (2 : ℝ) ≤ k := by linarith [div_pos three_pos p]
  rw [← le_sub_iff_add_le, div_le_iff₀ p] at big
  obtain ⟨P, good, B, h⟩ := C.delay (3 + 1 / k) (lt_add_of_pos_right _ (by positivity)) k (Nat.cast_pos.1 (two.trans_lt' two_pos))
  obtain ⟨A, le⟩ := good.le
  obtain ⟨δ, pos, ge⟩ := eventually_pure.1 (good.ge.filter_mono le_sup_right)
  obtain ⟨T, _, tail⟩ := tail_le C.moment
  obtain ⟨E, AE, BE, E0⟩ : ∃ E, A ≤ E ∧ B ≤ E ∧ 0 ≤ E := ⟨max A (max B 0), by simp⟩
  have wide : (1 / 2 : ℝ) ≤ 1 / 2 + k := by simp
  obtain ⟨K, shift⟩ := gauss_shift wide (Module.finrank ℚ F * (3 * k + 1))
  refine ⟨max (E ^ 2 * T ^ 2 * K) (3 * E ^ 2) / (δ ^ 2 / 2 * rexp (-1)), 3 * k + 1, fun ψ Z long => ?_⟩
  obtain ⟨γ, diff, bound, eq⟩ := h ψ
  have q1 := one_le_absNorm ψ.1.ne_bot; have a1 := one_le_archSize ψ.1 0
  have Z0 : 0 < Z := long.trans_lt' (by positivity)
  let D (s : ℂ) := ∑ 𝔫 ∈ ideals F Z, c 𝔫 * ψ.1.χ 𝔫 / (𝔫.absNorm : ℂ) ^ s
  have slowD : Slow D (1 / 2) (1 / 2 + k) := by
    simp only [D, mul_div_assoc, ← ψ.1.term_apply, ψ.1.term_eq, ← mul_assoc]; exact .sum ..
  have small {s : ℂ} (l : 1 / 2 ≤ s.re) := damping_le j (u := s - drift ψ.1 * I) (by simpa using l)
  have slowM := C.slow (b := 1 / 2 + k) ψ one_half_pos; have slowP := good.slow (b := 1 / 2 + k) ψ one_half_pos
  have rest := slow_sub slowM (Slow.mul ⟨(differentiableOn_damping (drift ψ.1) j).mono fun _ m => one_half_pos.trans_le m.1,
    1, zero_le_one, 0, fun s m => by simpa using small m.1⟩ slowD)
  obtain ⟨int, mean⟩ := shift _ (E ^ 2 * T ^ 2 * archSize ψ.1 0 ^ (3 * k + 1)) (((slow_of_size ψ.1 (C := B) diff (fun x => (3 + 1 / k) * (x - 1 / 2))
      (by fun_prop) fun s m => (bound s m).trans_eq (by ring_nf)).mul slowP).mul (rest.mul rest)) fun t => by
    obtain ⟨s, e, o, rfl⟩ : ∃ s : ℂ, (1 / 2 + k : ℝ) + t * I = s ∧ s.re = 1 / 2 + k ∧ s.im = t := ⟨_, rfl, by simp⟩
    have a : ‖γ s‖ ≤ E * (ψ.1.𝔪.absNorm * (archSize ψ.1 0 * (1 + |s.im|) ^ Module.finrank ℚ F)) ^ (3 * k + 1) := by
      have := one_le_archSize ψ.1 (s.im + 0)
      grw [bound s ⟨o ▸ wide, o.le⟩, BE, ← archSize_add, ← Real.rpow_natCast, conductor_rpow, o, add_zero]
      gcongr _ * rexp ?_; push_cast; exact le_of_eq (by field_simp; ring)
    have b : ‖C.M ψ s - damping j (s - drift ψ.1 * I) * D s‖ ≤ T * Z ^ (2 - s.re) := by
      grw [C.eq ψ (by linarith), ← mul_sub, norm_mul, small (o ▸ wide), one_mul]; exact tail _ _ _ Z0 (by linarith)
    have z : (Z ^ (2 - s.re)) ^ 2 * (ψ.1.𝔪.absNorm : ℝ) ^ (3 * k + 1) ≤ 1 := by
      grw [Real.rpow_le_rpow_of_nonpos (by positivity) long (by linarith), ← Real.rpow_mul (by simp), ← Real.rpow_mul_natCast (by simp),
        ← Real.rpow_add_natCast (by positivity)]
      exact Real.rpow_le_one_of_one_le_of_nonpos q1 (by rw [o]; push_cast; linarith)
    rw [e]
    refine ((norm_mul_le_of_le (norm_mul_le_of_le a ((le ψ s (by linarith)).trans AE)) (norm_mul_le_of_le b b)).trans_eq ?_).trans
      (mul_le_of_le_one_left (by positivity) z)
    simp only [mul_pow, pow_mul]; ring
  have line (s : ℂ) (o : s.re = 1 / 2) : conj (P ψ s) * conj (C.M ψ s) = γ s * C.M ψ s := by
    have : (𝓝[re ⁻¹' Ioo (1 / 2) 1] s).NeBot := mem_closure_iff_nhdsWithin_neBot.1 (by rw [closure_preimage_re]; norm_num [o])
    have t {f} (d : DifferentiableOn ℂ f {s | 0 < s.re}) : Tendsto (mirror f) (𝓝 s) (𝓝 (conj (f s))) :=
      ((differentiableAt_right d (by simp [o])).continuousAt.tendsto.comp (Continuous.tendsto' (by fun_prop) s _ (one_sub_conj o))).star
    exact tendsto_nhds_unique_of_eventuallyEq (((t (good.1 ψ)).mul (t (C.holomorphic ψ))).mono_left nhdsWithin_le_nhds)
      (((diff.mul slowM.1).continuousOn s ⟨o.ge, o.trans_le wide⟩).mono fun z m => ⟨m.1.le, by linarith [m.2]⟩)
      (eventually_nhdsWithin_of_forall (s := re ⁻¹' Ioo (1 / 2) 1) eq)
  have intD : Integrable fun t : ℝ => ‖D ((1 / 2 : ℝ) + t * I)‖ ^ 2 * rexp (-t ^ 2) :=
    .bdd_mul (by simpa using integrable_exp_neg_mul_sq one_pos) ((continuous_line slowD.1 wide).norm.pow 2).aestronglyMeasurable
      (.of_forall fun t => by rw [norm_pow, norm_norm]; exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun 𝔫 _ => term_le (σ := 0) c ψ.1 (by simp) 𝔫) 2)
      (c := (∑ 𝔫 ∈ ideals F Z, ‖c 𝔫‖ ^ 1 / (𝔫.absNorm : ℝ) ^ (0 : ℝ)) ^ 2)
  have key (t : ℝ) := have o : ((1 / 2 : ℝ) + t * I).re = 1 / 2 := by simp
    mul_le_mul_of_nonneg_right (sq_le_re (line _ o) ((le ψ _ (by simp)).trans AE) ((bound _ (by simp)).trans (by simpa))
      ((norm_mul_le_of_le (small o.ge) le_rfl).trans_eq (one_mul ‖D ((1 / 2 : ℝ) + t * I)‖))) (Real.exp_nonneg (-t ^ 2))
  simp only [add_mul, mul_assoc (3 * E ^ 2)] at key
  have total := (integral_mono_of_nonneg (f := fun t : ℝ => ‖C.M ψ ((1 / 2 : ℝ) + t * I)‖ ^ 2 * (δ ^ 2 / 2 * rexp (-1))) (.of_forall fun _ => by positivity)
    (int.fun_add (intD.const_mul (3 * E ^ 2))).restrict (ae_restrict_of_forall_mem measurableSet_Ioc fun t (m : t ∈ Ioc (-1) 1) => (key t).trans' (by
      grw [norm_mul, ← ge ψ _ (by simp), show t ^ 2 ≤ 1 by nlinarith [m.1, m.2]]; exact le_of_eq (by ring)))).trans
    (setIntegral_le_integral (int.fun_add (intD.const_mul _)) (.of_forall fun t => (key t).trans' (by positivity)))
  grw [integral_add int (intD.const_mul _), mean, integral_const_mul, integral_mul_const] at total
  simp only [D, ofReal_div, ofReal_one, ofReal_ofNat] at total
  grw [intervalIntegral.integral_of_le (by simp), div_mul_eq_mul_div (max ..), div_mul_eq_mul_div (max .. * _), le_div_iff₀ (by positivity), total,
    mul_one_add, mul_right_comm _ _ K]
  gcongr ?_ * _ + ?_ * _
  · simp
  · grw [← a1]; simp

end Automorphic.Adjoint.Continuation
