import Gln.GaussianModel.RankTwo.Automorphic.Twists.StripGrowth
import Gln.GaussianModel.RankTwo.Automorphic.Twists.RiemannImpliesLindelof

noncomputable section
namespace Automorphic.Twists
open Complex Set Filter Topology Metric GaussianFoundations.HeckeCharacters₂ ComplexConjugate
open scoped Real
variable {f g h f' g' : ℂ → ℂ} {a b a' b' ρ : ℝ} {s : ℂ}

theorem quotient_le (p : 0 ≤ ρ) (l : ρ < 1) : ∃ K, ∀ (f g : ℂ → ℂ) (M : ℝ), 0 < M → DifferentiableOn ℂ f (closedBall 0 1) →
    DifferentiableOn ℂ g (closedBall 0 1) → rexp (-M) ≤ ‖f 0‖ → (∀ z, ‖z‖ = 1 → ‖f z‖ ≤ 1 ∧ ‖g z * f z‖ ≤ 1) →
      ∀ z, ‖z‖ ≤ ρ → ‖g z‖ ≤ rexp (K * M) := by
  obtain ⟨r, lo, hi⟩ := exists_between l
  have pos := p.trans_lt lo
  have max {f : ℂ → ℂ} (d : DifferentiableOn ℂ f (closedBall 0 1)) (h : ∀ z, ‖z‖ = 1 → ‖f z‖ ≤ 1) {z} (m : ‖z‖ ≤ 1) : ‖f z‖ ≤ 1 :=
    norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := 0) (r := 1)) (d.diffContOnCl_ball le_rfl)
      (by simpa [frontier_ball] using h) (by simpa [closure_ball])
  refine ⟨2 * ρ / (r - ρ) + 1, fun f g M m d e low edge z near => ?_⟩
  obtain ⟨n, lt⟩ := exists_pow_lt_of_lt_one ((Real.exp_pos _).trans_le low) hi
  induction n generalizing f with
  | zero => exact absurd (max d (fun z h => (edge z h).1) (z := 0) (by simp)) (by simpa using lt)
  | succ n ih =>
  have sub : ball (0 : ℂ) r ⊆ closedBall 0 1 := (ball_subset_ball hi.le).trans ball_subset_closedBall
  by_cases! free : ∀ z ∈ ball 0 r, f z ≠ 0
  · obtain ⟨L, dl, l0, eq⟩ := exists_log pos (d.mono sub) free
    have mem : z ∈ ball 0 r := by simpa using near.trans_lt lo
    have : ‖L z‖ ≤ 2 * ρ / (r - ρ) * M := by
      refine (borelCaratheodory_zero m dl (fun w i => ?_) pos mem l0).trans ?_
      · have := max d (fun z h => (edge z h).1) (mem_closedBall_zero_iff.1 (sub i))
        grw [eq w i, ← low, ← Real.exp_add] at this
        simpa using this
      · rw [div_mul_eq_mul_div, mul_right_comm]; gcongr
    have le := max (e.mul d) (fun z h => (edge z h).2) (near.trans l.le)
    grw [Pi.mul_apply, norm_mul, eq z mem, ← low, ← neg_le_of_abs_le ((abs_re_le_norm _).trans this)] at le
    rwa [← Real.exp_add, ← neg_add, ← add_one_mul, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), one_mul] at le
  obtain ⟨w, i, zero⟩ := free
  have eq (z) : ‖f z‖ = ‖z - w‖ * ‖dslope f w z‖ := by rw [← norm_smul, sub_smul_dslope, zero, sub_zero]
  have le : ‖f 0‖ ≤ r * ‖(1 - conj w * 0) * dslope f w 0‖ := by grw [eq, ← mem_ball_zero_iff.1 i]; simp
  refine ih (fun z => (1 - conj w * z) * dslope f w z)
    (.mul (by fun_prop) ((differentiableOn_dslope (mem_of_superset (isOpen_ball.mem_nhds i) sub)).2 d))
    (by grw [low, le, hi, one_mul]) (fun z o => ?_) (lt_of_mul_lt_mul_left (pow_succ' r n ▸ lt.trans_le le) pos.le)
  have : 1 - conj w * z = conj (z - w) * z := by simp [sub_mul, conj_mul', o]
  simpa only [this, norm_mul, norm_conj, o, mul_one, ← eq] using edge z o

namespace Tame

theorem mono (h : Tame f a b) (l : a ≤ a') (u : b' ≤ b) : Tame f a' b' := let ⟨d, M, e⟩ := h
  ⟨d.mono fun _ m => Icc_subset_Icc l u m, M, fun s m => e s (Icc_subset_Icc l u m)⟩

theorem eventually (h : Tame f a b) : ∀ᶠ C in atTop, ∀ s : ℂ, s.re ∈ Icc a b → ‖f s‖ ≤ rexp (C * (1 + |s.im|) ^ 2) :=
  let ⟨_, M, e⟩ := h; (eventually_ge_atTop M).mono fun C l s m => by grw [e s m, l]

theorem translate (h : Tame f a b) (t : ℝ) : Tame (fun s => f (s + t * I)) a b := by
  obtain ⟨C, e, p⟩ := (h.eventually.and (eventually_ge_atTop 0)).exists
  refine ⟨h.1.comp (by fun_prop) fun s m => by simpa using m, C * (1 + |t|) ^ 2, fun s m => ?_⟩
  grw [e _ (by simpa using m), add_im, mul_I_im, ofReal_re, one_add_abs_le]
  exact le_of_eq (by ring_nf)

theorem of_slow (h : Slow f a b) : Tame f a b := by
  obtain ⟨d, M, p, k, e⟩ := h
  refine of_le d M k fun s m => ?_
  grw [e s m, Real.exp_nat_mul, ← Real.add_one_le_exp, abs_im_le_norm]
  gcongr _ * ?_ ^ _; nlinarith [norm_nonneg s]

theorem quotient (d : DifferentiableOn ℂ g {s | 0 < s.re}) (eq : ∀ s : ℂ, 0 < s.re → h s = g s * f s) (den : ∀ b, Tame f 0 b)
    (num : ∀ b, Tame h 0 b) (low : ∃ᶠ c in atTop, ∃ δ > 0, ∀ s : ℂ, s.re = c → δ ≤ ‖f s‖) (p : 0 < a) : Tame g a b := by
  obtain ⟨c, ⟨δ, pos, low⟩, ca, cb⟩ := (low.and_eventually ((eventually_ge_atTop a).and (eventually_ge_atTop b))).exists
  have r0 : 0 < c - a / 2 := by linarith
  obtain ⟨K, le⟩ := quotient_le (ρ := (c - a) / (c - a / 2)) (div_nonneg (by linarith) r0.le) ((div_lt_one r0).2 (by linarith))
  obtain ⟨C, cf, ch, c0, cδ⟩ := ((den (2 * c)).eventually.and ((num (2 * c)).eventually.and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop (-δ.log))))).exists
  refine ⟨d.mono fun s m => p.trans_le m.1, K * 2 * C * (1 + c) ^ 2, fun s m => ?_⟩
  set M := C * ((1 + |s.im|) * (1 + c)) ^ 2 with M_eq
  have c0' := p.trans_le ca
  have CM : C ≤ M := le_mul_of_one_le_right c0.le (one_le_pow₀ (by nlinarith [abs_nonneg s.im]))
  let w (z : ℂ) := c + s.im * I + (c - a / 2 : ℝ) * z
  have mem {z : ℂ} (i : z ∈ closedBall 0 1) : 0 < (w z).re ∧ (w z).re ∈ Icc 0 (2 * c) ∧ C * (1 + |(w z).im|) ^ 2 ≤ M := by
    rw [mem_closedBall_zero_iff] at i
    obtain ⟨l, u⟩ := abs_le.1 ((abs_re_le_norm z).trans i)
    rw [show (w z).re = c + (c - a / 2) * z.re by simp [w], show (w z).im = s.im + (c - a / 2) * z.im by simp [w]]
    refine ⟨by nlinarith, ⟨by nlinarith, by nlinarith⟩, ?_⟩
    grw [one_add_abs_le, abs_mul, abs_im_le_norm z, i, abs_of_pos r0, M_eq]; gcongr; linarith
  have := le (fun z => f (w z) / rexp M) (g ∘ w) (2 * M) (by positivity)
    (((den _).1.comp (f := w) (by fun_prop) fun z i => (mem i).2.1).div_const _) (d.comp (by fun_prop) fun z i => (mem i).1) ?_ (fun z o => ?_)
    ((s.re - c) / (c - a / 2) : ℝ) ?_
  · convert this using 2
    · simp only [Function.comp, w, ← ofReal_mul, mul_div_cancel₀ _ r0.ne']; congr 1; apply Complex.ext <;> simp
    · ring
  · grw [norm_div, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), ← low _ (by simp [w]), ← Real.exp_log pos, ← Real.exp_sub]
    gcongr; linarith
  · obtain ⟨l, i, u⟩ := mem (mem_closedBall_zero_iff.2 o.le)
    simp only [Function.comp, ← mul_div_assoc, ← eq _ l, norm_div, norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), div_le_one (Real.exp_pos _)]
    exact ⟨by grw [cf _ i, u], by grw [ch _ i, u]⟩
  · rw [norm_real, norm_div, Real.norm_of_nonneg r0.le, Real.norm_of_nonpos (by linarith [m.2])]; gcongr; linarith [m.1]

end Tame

def Steady {X : Type} (ℓ : X → ℝ → ℝ) : Prop := ∃ n : ℝ, ∀ x t u, |ℓ x (u + t) - ℓ x t| ≤ n * Real.log (1 + |u|)

variable {X : Type} {ℓ : X → ℝ → ℝ}

theorem Steady.mul (h : Steady ℓ) (c : ℝ) : Steady fun x t => c * ℓ x t := let ⟨n, h⟩ := h
  ⟨|c| * n, fun x t u => by grw [← mul_sub, abs_mul, h, mul_assoc]⟩

theorem steady_log {w : X → ℝ → ℝ} (n : ℕ) (p : ∀ x t, 0 < w x t) (h : ∀ x t u, w x (u + t) ≤ w x t * (1 + |u|) ^ n) :
    Steady fun x t => (w x t).log := by
  have this (x t u) : (w x (u + t)).log - (w x t).log ≤ n * Real.log (1 + |u|) := by
    rw [sub_le_iff_le_add', ← Real.log_pow, ← Real.log_mul (p x t).ne' (by positivity)]
    exact Real.log_le_log (p ..) (h ..)
  exact ⟨n, fun x t u => abs_sub_le_iff.2 ⟨this .., by simpa using this x (u + t) (-u)⟩⟩

theorem Steady.lines (h : Steady ℓ) (lt : a < b) (σ M : ℝ) : ∃ K, ∀ x g, Tame g a b →
    (∀ s : ℂ, s.re = a ∨ s.re = b → ‖g s‖ ≤ M * rexp (ℓ x s.im * (s.re - σ))) →
      ∀ s : ℂ, s.re ∈ Icc a b → ‖g s‖ ≤ K * rexp (ℓ x s.im * (s.re - σ)) := by
  obtain ⟨n, h⟩ := h
  obtain ⟨k, le⟩ := exists_nat_ge (max (n * |a - σ|) (n * |b - σ|))
  refine ⟨|M| * (2 * (1 + (b - a))) ^ k, fun x g t edge s m => ?_⟩
  have := ((t.translate s.im).mul (.of_mild ((Mild.exp (-ℓ x s.im : ℝ)).translate (-σ)))).phragmen (k := k) lt (abs_nonneg M) (fun z o => ?_) s.re m
  · simpa [norm_exp, Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _), ← sub_eq_add_neg] using this
  have l : n * |z.re - σ| ≤ k := by rcases o with o | o <;> simp_all
  have e := edge (z + s.im * I) (by simpa using o)
  grw [norm_mul, e, norm_exp, mul_assoc, ← Real.exp_add, ← Real.exp_log (x := (1 + |z.im|) ^ k) (by positivity), Real.log_pow]
  gcongr; exact le_abs_self M
  have := Real.log_nonneg (by simp : 1 ≤ 1 + |z.im|)
  grw [← l, mul_right_comm n, ← h x s.im, ← abs_mul, ← le_abs_self]
  simp; linarith

end Automorphic.Twists
