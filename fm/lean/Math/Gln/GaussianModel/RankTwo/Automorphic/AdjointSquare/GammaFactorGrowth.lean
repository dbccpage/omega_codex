import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.HolomorphicQuotients

noncomputable section
namespace Automorphic.Adjoint
open Complex Set Filter Topology GaussianFoundations.HeckeCharacters₂ ComplexConjugate Twists
open scoped Real
variable {X : Type} {P Q f g : X → ℂ → ℂ} {ℓ ℓ' : X → ℝ → ℝ} {μ : X → ℂ} {s : ℂ} {a b : ℝ}

def mirror (f : ℂ → ℂ) (s : ℂ) : ℂ := conj (f (1 - conj s))

@[simp] theorem norm_mirror (f) : ‖mirror f s‖ = ‖f (1 - conj s)‖ := norm_conj _

theorem one_sub_conj (h : s.re = 1 / 2) : 1 - conj s = s := Complex.ext (by norm_num [h]) (by simp)

theorem entire_mirror {f : ℂ → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ (mirror f) :=
  differentiableOn_univ.1 (differentiableOn_mirror fun _ _ => h _)

theorem differentiableAt_right {f : ℂ → ℂ} (h : DifferentiableOn ℂ f {s | a < s.re}) (p : a < s.re) : DifferentiableAt ℂ f s :=
  h.differentiableAt ((isOpen_lt continuous_const continuous_re).mem_nhds p)

theorem tame_mirror {f : ℂ → ℂ} (h : Tame f (1 - b) (1 - a)) (d : ∀ s : ℂ, s.re ∈ Icc (1 - b) (1 - a) → DifferentiableAt ℂ f s) :
    Tame (mirror f) a b := by
  have mem (s : ℂ) (m : s.re ∈ Icc a b) : (1 - conj s).re ∈ Icc (1 - b) (1 - a) := by simp; constructor <;> linarith [m.1, m.2]
  exact ⟨differentiableOn_mirror fun s m => d _ (mem s m), h.2.imp fun C h s m => by simpa using h _ (mem s m)⟩

structure Harmless (P : X → ℂ → ℂ) : Prop where
  holomorphic (x) : DifferentiableOn ℂ (P x) {s | 0 < s.re}
  le : ∃ C, ∀ x (s : ℂ), 0 < s.re → ‖P x s‖ ≤ C
  ge : ∀ᶠ σ : ℝ in 𝓝[>] 0 ⊔ pure (1 / 2), ∃ c > 0, ∀ x (s : ℂ), s.re = σ → c ≤ ‖P x s‖

namespace Harmless

theorem one : Harmless fun (_ : X) _ => 1 := ⟨by simp, ⟨1, by simp⟩, .of_forall fun _ => ⟨1, by simp⟩⟩

theorem mul (h : Harmless P) (k : Harmless Q) : Harmless fun x s => P x s * Q x s := by
  obtain ⟨d, ⟨C, le⟩, ge⟩ := h; obtain ⟨d', ⟨C', le'⟩, ge'⟩ := k
  refine ⟨fun x => (d x).mul (d' x), ⟨_, fun x s p => norm_mul_le_of_le (le x s p) (le' x s p)⟩, ?_⟩
  filter_upwards [ge, ge'] with σ ⟨c, p, l⟩ ⟨c', p', l'⟩
  exact ⟨_, mul_pos p p', fun x s e => by grw [norm_mul, ← l x s e, ← l' x s e]⟩

theorem prod {ι} (S : Finset ι) {P : ι → X → ℂ → ℂ} (h : ∀ i ∈ S, Harmless (P i)) : Harmless fun x s => ∏ i ∈ S, P i x s := by
  convert Finset.prod_induction P Harmless (fun _ _ => mul) one h; simp

theorem ratio (h : ∀ x, 0 ≤ (μ x).re) (p : 0 ≤ a) : Harmless fun x s => (s + μ x) / (s + μ x + a) := by
  have pos (x) {s : ℂ} (l : 0 < s.re) : s + μ x + a ≠ 0 := ne_zero_of_re_pos (by simp; linarith [h x])
  refine ⟨fun x => .div (by fun_prop) (by fun_prop) fun s => pos x, ⟨1, fun x s l => ?_⟩, ?_⟩
  · rw [norm_div]; refine div_le_one_of_le₀ (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
    simp [normSq_apply]; nlinarith [h x]
  filter_upwards [show ∀ᶠ σ : ℝ in 𝓝[>] 0 ⊔ pure (1 / 2), 0 < σ from ⟨self_mem_nhdsWithin, one_half_pos (α := ℝ)⟩] with σ l
  refine ⟨σ / (σ + a), by positivity, fun x s e => ?_⟩
  have : σ ≤ ‖s + μ x‖ := (re_le_norm _).trans' (by simp [e, h])
  grw [norm_div, div_le_div_iff₀ (by positivity) (norm_pos_iff.2 (pos x (e ▸ l))), norm_add_le (s + μ x), norm_real, Real.norm_of_nonneg p]
  nlinarith

theorem euler {l r : ℝ} (p : 0 < l) (h : ∀ x, μ x = 0 ∨ ‖μ x‖ = rexp (l * r)) (n : r ≠ 1 / 2) : Harmless fun x s => 1 - μ x * exp (-s * l) := by
  refine ⟨fun x => by fun_prop, ⟨1 + rexp (l * r), fun x s o => norm_sub_le_of_le norm_one.le ?_⟩, ?_⟩
  · rcases h x with h | h
    · simp [h, Real.exp_nonneg]
    · rw [norm_mul, h, norm_exp, ← Real.exp_add]; simp; positivity
  filter_upwards [show ∀ᶠ σ : ℝ in 𝓝[>] 0 ⊔ pure (1 / 2), σ ≠ r from
    ⟨(nhdsGT_le_nhdsNE 0).trans (nhdsNE_le_cofinite 0) (eventually_cofinite_ne r), n.symm⟩] with σ o
  refine ⟨min 1 |1 - rexp (l * (r - σ))|, by simp [sub_eq_zero, eq_comm (a := (1 : ℝ)), p.ne', o.symm], fun x s e => ?_⟩
  rcases h x with h | h
  · simp [h]
  grw [min_le_right, ← abs_norm_sub_norm_le, norm_mul, h, norm_exp, ← Real.exp_add]; simp [e]; ring_nf; rfl

end Harmless

def Delay (f : X → ℂ → ℂ) (ℓ : X → ℝ → ℝ) : Prop := ∀ k : ℕ, 0 < k → ∃ P, Harmless P ∧ ∃ C, ∀ x, ∃ γ : ℂ → ℂ,
  DifferentiableOn ℂ γ (re ⁻¹' Icc (1 / 2) (1 / 2 + k)) ∧
    (∀ s : ℂ, s.re ∈ Icc (1 / 2 : ℝ) (1 / 2 + k) → ‖γ s‖ ≤ C * rexp (ℓ x s.im * (s.re - 1 / 2))) ∧
      ∀ s : ℂ, s.re ∈ Ioo (1 / 2) 1 → mirror (P x) s * mirror (f x) s = γ s * f x s

namespace Delay

theorem of_symm (h : ∀ x, ∃ c : ℂ, ‖c‖ ≤ 1 ∧ ∀ s, mirror (f x) s = c * f x s) : Delay f fun _ _ => 0 := fun _ _ =>
  ⟨_, .one, 1, fun x => let ⟨c, l, e⟩ := h x; ⟨fun _ => c, by simp, by simp [l], fun s _ => by rw [e]; simp [mirror]⟩⟩

theorem mul (h : Delay f ℓ) (h' : Delay g ℓ') : Delay (fun x s => f x s * g x s) fun x t => ℓ x t + ℓ' x t := fun k p => by
  obtain ⟨P, a, C, h⟩ := h k p; obtain ⟨Q, b, D, h'⟩ := h' k p
  refine ⟨_, a.mul b, C * D, fun x => ?_⟩
  obtain ⟨γ, d, l, e⟩ := h x; obtain ⟨γ', d', l', e'⟩ := h' x
  refine ⟨fun s => γ s * γ' s, d.mul d', fun s m => (norm_mul_le_of_le (l s m) (l' s m)).trans_eq (by rw [add_mul, Real.exp_add]; ring), fun s m => ?_⟩
  simp only [mirror, map_mul] at e e' ⊢
  linear_combination congr($(e s m) * $(e' s m))

theorem prod {ι} (S : Finset ι) {f : ι → X → ℂ → ℂ} {ℓ : ι → X → ℝ → ℝ} (h : ∀ i, Delay (f i) (ℓ i)) :
    Delay (fun x s => ∏ i ∈ S, f i x s) fun x t => ∑ i ∈ S, ℓ i x t := by
  induction S using Finset.cons_induction with
  | empty => exact of_symm fun _ => ⟨1, by simp [mirror]⟩
  | cons i S _ ih => simpa only [Finset.prod_cons, Finset.sum_cons] using (h i).mul ih

theorem mono (h : Delay f ℓ) (eq : ∀ x (s : ℂ), s.re ∈ Ioo 0 1 → s.re ≠ 1 / 2 → g x s = f x s) (le : ∀ x t, ℓ x t ≤ a + ℓ' x t) :
    Delay g ℓ' := fun k p => by
  obtain ⟨P, b, C, h⟩ := h k p
  refine ⟨P, b, |C| * rexp (|a| * k), fun x => (h x).imp fun γ ⟨d, l, e⟩ => ⟨d, fun s m => ?_, fun s m => ?_⟩⟩
  · have := sub_nonneg.2 m.1
    grw [l s m, mul_assoc, ← Real.exp_add]; gcongr; exact le_abs_self C
    grw [le, add_mul]; gcongr; exacts [le_abs_self a, by linarith [m.2]]
  · have ⟨l, u⟩ := m
    rw [eq x s ⟨by linarith, u⟩ l.ne', ← e s m]; unfold mirror
    rw [eq x] <;> simp only [mem_Ioo, sub_re, one_re, conj_re] <;> grind

theorem inv (h : Harmless P) (n : ∀ x (s : ℂ), 0 < s.re → P x s ≠ 0) : Delay (fun x s => (P x s)⁻¹) fun _ _ => 0 := fun _ _ =>
  ⟨P, h, h.le.imp fun C l x => ⟨P x, (h.1 x).mono fun s m => one_half_pos.trans_le m.1,
    fun s m => by simpa using l x s (one_half_pos.trans_le m.1),
    fun s m => by simp [mirror, n x s (one_half_pos.trans m.1), n x (1 - conj s) (by simpa using m.2)]⟩⟩

theorem pole (τ : X → ℝ) : Delay (fun x s => (s - τ x * I)⁻¹) fun _ _ => 0 := fun k _ => by
  have := k.cast_nonneg (α := ℝ)
  refine ⟨_, .ratio (μ := fun x => -(τ x * I)) (a := 2 * k) (by simp) (by positivity), 1, fun x =>
    ⟨fun s => (s - τ x * I) / (1 - s + τ x * I + 2 * k), .div (by fun_prop) (by fun_prop) fun s m => ne_zero_of_re_pos ?_, fun s m => ?_, fun s m => ?_⟩⟩
  · simp; linarith [m.2]
  · rw [zero_mul, Real.exp_zero, one_mul, norm_div]; refine div_le_one_of_le₀ (Real.sqrt_le_sqrt ?_) (norm_nonneg _)
    simp [normSq_apply]; nlinarith [m.2]
  · have a : s - τ x * I ≠ 0 := ne_zero_of_re_pos (by simp; linarith [m.1])
    have b : 1 - s + τ x * I ≠ 0 := ne_zero_of_re_pos (by simpa using m.2)
    simp [mirror, map_ofNat]; field_simp

theorem exp (r : X → ℝ) : Delay (fun x s => exp (r x / 2 * s)) fun x _ => -r x := fun _ _ =>
  ⟨_, .one, 1, fun x => ⟨fun s => .exp (-r x * (s - 1 / 2)), by fun_prop, by simp [norm_exp],
    fun s _ => by simp [mirror, ← exp_conj, map_ofNat, ← exp_add]; ring_nf⟩⟩

end Delay

theorem differentiableAt_gammaℝ (p : 0 < s.re) : DifferentiableAt ℂ Gammaℝ s := by
  simpa using (differentiable_Gammaℝ_inv s).fun_inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos p))

theorem gammaℝ_le (p : 0 < a) (b) : ∃ M, ∀ s : ℂ, s.re ∈ Icc a b → ‖Gammaℝ s‖ ≤ M := by
  refine ((isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn (f := fun x : ℝ => Gammaℝ x) fun x m =>
    ((differentiableAt_gammaℝ (p.trans_le m.1)).continuousAt.comp continuous_ofReal.continuousAt).continuousWithinAt).imp fun M l s m => ?_
  grw [← l _ m]
  simp only [Gammaℝ, norm_mul, norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  gcongr ?_ * ?_; simp
  grw [norm_gamma_le (by simp; linarith [m.1]), Real.le_norm_self (Real.Gamma _), ← norm_real, ← Gamma_ofReal]; simp

theorem gammaℝ_add (p : 0 < s.re) (k : ℕ) : (∏ j ∈ .range k, (s + 2 * j)) * Gammaℝ s = (2 * π) ^ k * Gammaℝ (s + 2 * k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih, Nat.cast_succ, mul_add_one, ← add_assoc,
      Gammaℝ_add_two (ne_zero_of_re_pos (by simp; positivity))]
    field_simp; ring

theorem Delay.gamma (h : ∀ x, 0 ≤ (μ x).re) : Delay (fun x s => Gammaℝ (s + μ x)) fun x t => -1 * Real.log (1 + ‖t * I + μ x‖) := fun k p => by
  have one : (1 : ℝ) ≤ k := mod_cast p
  have good : Harmless fun x s => (∏ j ∈ .range k, (s + μ x + 2 * j)) / (s + μ x + 2 * k) ^ k := by
    convert Harmless.prod (.range k) fun j m => Harmless.ratio (μ := fun x => μ x + 2 * j) (a := 2 * k - 2 * j)
      (fun x => by have := h x; simp; positivity) (by simpa using (Finset.mem_range.1 m).le) using 3
    simp [add_assoc]
  obtain ⟨C, le⟩ := good.le
  obtain ⟨K, lines⟩ := ((steady_log (w := fun x t => 1 + ‖t * I + μ x‖) 1 (fun _ _ => by positivity) fun x t u => by
    grw [ofReal_add, add_mul, add_assoc, norm_add_le (u * I)]; simp; nlinarith [abs_nonneg u, norm_nonneg (t * I + μ x)]).mul (-1)).lines
      (a := 1 / 2) (b := 1 / 2 + k) (by linarith) (1 / 2) (max C ((4 * π) ^ k))
  refine ⟨_, good, K, fun x => ?_⟩
  have := h x
  let G (s : ℂ) := (2 * π) ^ k * Gammaℝ (s + μ x + 2 * k) / (s + μ x + 2 * k) ^ k
  have pos {s : ℂ} (p : 0 < s.re) : 0 < (s + μ x).re := by simp; linarith
  have eq {s : ℂ} (p : 0 < s.re) : G s = (∏ j ∈ .range k, (s + μ x + 2 * j)) / (s + μ x + 2 * k) ^ k * Gammaℝ (s + μ x) := by
    rw [div_mul_eq_mul_div, gammaℝ_add (pos p)]
  have mem {s : ℂ} (m : s.re ∈ Icc (1 - (1 / 2 + k : ℝ)) (1 - 1 / 2)) : (s + μ x + 2 * k).re ∈ Icc 1 (1 + (μ x).re + 2 * k) := by
    simp; constructor <;> linarith [m.1, m.2]
  have d (s) (m : s.re ∈ Icc (1 - (1 / 2 + k : ℝ)) (1 - 1 / 2)) : DifferentiableAt ℂ G s := have p := one_pos.trans_le (mem m).1
    .div (.const_mul ((differentiableAt_gammaℝ p).comp (f := fun s => s + μ x + 2 * k) s (by fun_prop)) _) (by fun_prop) (pow_ne_zero _ (ne_zero_of_re_pos p))
  obtain ⟨M, bound⟩ := gammaℝ_le one_pos (1 + (μ x).re + 2 * k)
  have tame := (tame_mirror (.of_le (fun s m => (d s m).differentiableWithinAt) (‖(2 * π : ℂ) ^ k‖ * M) 0 fun s m => by
    grw [norm_div, norm_mul, norm_pow (s + _ + _), ← (mem m).1.trans (re_le_norm _), bound _ (mem m)]; simp) d).mul (.of_mild (mild_gammaℝ.translate (μ x)))
  refine ⟨_, tame.1, lines x _ tame fun s o => ?_, fun s m => ?_⟩
  · have p : 0 < s.re := by rcases o with o | o <;> linarith
    have ne := Gammaℝ_ne_zero_of_re_pos (pos p)
    rw [norm_mul, norm_mirror, ← norm_mul]
    rcases o with o | o
    · grw [one_sub_conj o, eq p, mul_inv_cancel_right₀ ne, le x s p]; simp [o]
    have e : 1 - conj s + μ x + 2 * k = s + μ x := Complex.ext (by simp; linarith) (by simp)
    have a : 1 ≤ ‖s + μ x‖ := (re_le_norm _).trans' (by simp; linarith)
    have b : ‖s.im * I + μ x‖ ≤ ‖s + μ x‖ := Real.sqrt_le_sqrt (by simp [normSq_apply]; nlinarith)
    simp only [G, e]
    grw [div_mul_eq_mul_div, mul_inv_cancel_right₀ ne, ← le_max_right, o, add_sub_cancel_left, mul_comm _ (k : ℝ), Real.exp_nat_mul, ← mul_pow,
      ← div_pow, norm_pow, neg_one_mul, Real.exp_neg, Real.exp_log (by positivity)]
    gcongr; simp [abs_of_pos Real.pi_pos]; field_simp; linarith
  · rw [inv_mul_cancel_right₀ (Gammaℝ_ne_zero_of_re_pos (pos (one_half_pos.trans m.1)))]; unfold mirror
    rw [eq (by simpa using m.2), map_mul]

end Automorphic.Adjoint
