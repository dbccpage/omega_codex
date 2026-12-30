import Gln.GaussianModel.RankTwo.Automorphic.AdjointSquare.GammaFactorGrowth

noncomputable section
namespace Automorphic.Adjoint
open Complex Set Filter Topology GaussianFoundations.HeckeCharacters₂ ComplexConjugate Twists
open scoped Real
variable {X : Type} {D E R : X → ℂ → ℂ} {ℓ : X → ℝ → ℝ} {z : X → ℂ} {f g f' g' : ℂ → ℂ} {s w : ℂ} {l r : ℝ}

theorem eventually_ne (d : Differentiable ℂ f) (n : f w ≠ 0) (s) : ∀ᶠ z in 𝓝[≠] s, f z ≠ 0 :=
  (d.analyticAt s).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h =>
    n (AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (fun z _ => d.analyticAt z) isPreconnected_univ trivial h trivial)

theorem eq_of_near {Y : Type} [TopologicalSpace Y] [T2Space Y] {f g : ℂ → Y} (a : ContinuousAt f s) (b : ContinuousAt g s)
    (h : ∃ᶠ z in 𝓝 s, f z = g z) : f s = g s := tendsto_nhds_unique_of_frequently_eq a b h

def Divides (f g : ℂ → ℂ) (s : ℂ) : Prop := ∃ h, AnalyticAt ℂ h s ∧ ∀ᶠ z in 𝓝[≠] s, g z = h z * f z

namespace Divides

theorem of_eq {h : ℂ → ℂ} (d : Differentiable ℂ h) (e : ∀ z, g z = h z * f z) : Divides f g s := ⟨h, d.analyticAt s, .of_forall e⟩

theorem rfl : Divides f f s := of_eq (differentiable_const 1) (by simp)

theorem of_ne (a : Differentiable ℂ f) (b : Differentiable ℂ g) (n : f s ≠ 0) : Divides f g s :=
  ⟨g / f, (b.analyticAt s).div (a.analyticAt s) n, (eventually_ne a n s).mono fun z n => by simp [n]⟩

theorem mul : Divides f g s → Divides f' g' s → Divides (fun z => f z * f' z) (fun z => g z * g' z) s := fun ⟨_, a, e⟩ ⟨_, a', e'⟩ =>
  ⟨_, a.fun_mul a', by filter_upwards [e, e'] with z e e'; rw [e, e']; ring⟩

theorem trans : Divides f g s → Divides g g' s → Divides f g' s := fun ⟨_, a, e⟩ ⟨_, a', e'⟩ =>
  ⟨_, a.fun_mul a', by filter_upwards [e, e'] with z e e'; rw [e', e]; ring⟩

theorem line (d : Differentiable ℂ f) (n : f w ≠ 0) (o : s.re = 1 / 2) : Divides f (mirror f) s := by
  obtain ⟨k, g, a, ne, eq⟩ := (d.analyticAt s).exists_eventuallyEq_pow_smul_nonzero_iff.2
    (not_eventually.2 ((eventually_ne d n s).frequently.filter_mono nhdsWithin_le_nhds))
  have t : Tendsto (fun z => 1 - conj z) (𝓝 s) (𝓝 s) := Continuous.tendsto' (by fun_prop) _ _ (one_sub_conj o)
  obtain ⟨U, m, u⟩ := (t.eventually (analyticAt_iff_eventually_differentiableAt.1 a)).exists_mem
  refine ⟨fun z => (-1) ^ k * mirror g z / g z, .div (analyticAt_const.mul ((differentiableOn_mirror u).analyticAt m)) a ne, nhdsWithin_le_nhds ?_⟩
  filter_upwards [eq, t.eventually eq, a.continuousAt.eventually_ne ne] with z e e' n
  have : conj (1 - conj z - s) = -1 * (z - s) := by simp; linear_combination one_sub_conj o
  simp only [mirror, e, e', smul_eq_mul, map_mul, map_pow, this, mul_pow]; field_simp

end Divides

theorem exists_quotient (a : Differentiable ℂ f) (b : Continuous g) (n : f w ≠ 0) (h : ∀ s : ℂ, 0 < s.re → Divides f g s) :
    ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ {s | 0 < s.re} ∧ ∀ s : ℂ, 0 < s.re → g s = γ s * f s := by
  choose! h d e using h
  have eq (s : ℂ) (p : 0 < s.re) := eq_of_near b.continuousAt ((d s p).continuousAt.mul (a s).continuousAt)
    ((e s p).frequently.filter_mono nhdsWithin_le_nhds)
  refine ⟨fun s => h s s, fun s p => ((d s p).congr (g := fun s => h s s) (eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ rfl)).differentiableWithinAt, eq⟩
  filter_upwards [e s p, eventually_ne a n s, nhdsWithin_le_nhds ((isOpen_lt continuous_const continuous_re).mem_nhds p)] with z e n p
  exact mul_right_cancel₀ n (e ▸ eq z p)

def Clears (D : X → ℂ → ℂ) : Prop := ∃ P, Harmless P ∧ (∀ x, Differentiable ℂ (P x)) ∧ (∀ b, ∃ C, ∀ x (s : ℂ), b ≤ s.re → ‖P x s‖ ≤ C) ∧
  ∀ x (s : ℂ), s.re ≠ 1 / 2 → Divides (D x) (mirror (P x)) s

namespace Clears

theorem of_ne (d : ∀ x, Differentiable ℂ (D x)) (n : ∀ x (s : ℂ), s.re ≠ 1 / 2 → D x s ≠ 0) : Clears D :=
  ⟨_, .one, by simp, fun _ => ⟨1, by simp⟩, fun x s o => .of_ne (d x) (entire_mirror (by simp)) (n x s o)⟩

theorem mono (h : Clears E) (d : ∀ x s, Divides (D x) (E x) s) : Clears D :=
  h.imp fun _ ⟨a, b, c, e⟩ => ⟨a, b, c, fun x s o => (d x s).trans (e x s o)⟩

theorem mul : Clears D → Clears E → Clears (D * E) := fun ⟨_, a, b, c, d⟩ ⟨_, a', b', c', d'⟩ =>
  ⟨_, a.mul a', fun x => (b x).mul (b' x), fun b => let ⟨_, l⟩ := c b; let ⟨_, l'⟩ := c' b; ⟨_, fun x s p => norm_mul_le_of_le (l x s p) (l' x s p)⟩,
    fun x s o => by convert (d x s o).mul (d' x s o) <;> simp [mirror]⟩

theorem prod {ι} (S : Finset ι) {D : ι → X → ℂ → ℂ} (h : ∀ i, Clears (D i)) : Clears fun x s => ∏ i ∈ S, D i x s := by
  convert Finset.prod_induction (s := S) D Clears (fun _ _ => mul) (of_ne (by simp) (by simp)) fun i _ => h i; simp

theorem periodic (p : 0 < l) (h : ∀ x, (z x).re = r) : Clears fun x s => 1 - exp (l * (s - z x)) := by
  by_cases o : r = 1 / 2
  · refine of_ne (by fun_prop) fun x s n e => n ?_
    simpa [norm_exp, p.ne', sub_eq_zero, h, o] using congr(‖$((sub_eq_zero.1 e).symm)‖)
  refine ⟨_, .euler (μ := fun x => exp (l * (1 - conj (z x)))) (r := 1 - r) p (by simp [norm_exp, h]) (by grind), by fun_prop,
    fun b => ⟨1 + rexp (l * (1 - r)) * rexp (-(b * l)), fun x s m => norm_sub_le_of_le norm_one.le ?_⟩, fun x s _ => .of_eq (differentiable_const 1) fun s => ?_⟩
  · simp [norm_exp, h]; gcongr
  · simp [mirror, ← exp_conj, ← exp_add]; ring_nf

theorem shift (p : 0 < l) (u : X → Circle) (c : ℂ) : Clears fun x s => 1 - u x * c * exp (-l * s) := by
  by_cases o : c = 0
  · exact of_ne (by fun_prop) (by simp [o])
  refine (periodic (z := fun x => log (u x * c) / l) (r := ‖c‖.log / l) p (by simp [log_re])).mono fun x _ =>
    .of_eq (h := fun s => -exp (l * s) / (u x * c)) (by fun_prop) fun s => ?_
  rw [mul_sub (l : ℂ), mul_div_cancel₀ _ (mod_cast p.ne'), exp_sub, exp_log (by simpa), neg_mul, exp_neg]
  have := (u x).coe_ne_zero
  field_simp; ring

theorem delay (h : Clears D) (entire : ∀ x, Differentiable ℂ (R x)) (tame : ∀ x a b, Tame (R x) a b)
    (low : ∀ᶠ c in atTop, ∃ δ > 0, ∀ x (s : ℂ), s.re = c → δ ≤ ‖R x s‖)
    (div : ∀ x, ∃ γ : ℂ → ℂ, DifferentiableOn ℂ γ {s | 0 < s.re} ∧ ∀ s : ℂ, 0 < s.re → D x s * mirror (R x) s = γ s * R x s) (steady : Steady ℓ)
    (growth : ∃ᶠ A in atTop, ∃ C, ∀ x (s : ℂ), s.re = A → ‖mirror (R x) s‖ ≤ C * rexp (ℓ x s.im * (A - 1 / 2))) : Delay R ℓ := fun k _ => by
  obtain ⟨P, good, d, bound, dvd⟩ := h
  obtain ⟨A, ⟨C, far⟩, ⟨δ, pos, ge⟩, big⟩ := (growth.and_eventually (low.and (eventually_gt_atTop (1 / 2 + k : ℝ)))).exists
  have lt : 1 / 2 < A := big.trans_le' (by simp)
  obtain ⟨B, le⟩ := bound (1 - A)
  obtain ⟨K, lines⟩ := steady.lines lt (1 / 2) (max B (B * C / δ))
  refine ⟨P, good, K, fun x => ?_⟩
  have ne := norm_pos_iff.1 (pos.trans_le (ge x A rfl))
  have d' := entire_mirror (d x)
  obtain ⟨γ, diff, eq⟩ := exists_quotient (entire x) (d'.fun_mul (entire_mirror (entire x))).continuous ne fun s p => by
    by_cases o : s.re = 1 / 2
    · exact .trans (.line (entire x) ne o) (.of_eq d' fun _ => rfl)
    obtain ⟨γ, diff, eq⟩ := div x
    have m := (isOpen_lt continuous_const continuous_re).mem_nhds p
    exact .trans ⟨γ, diff.analyticAt m, nhdsWithin_le_nhds (mem_of_superset m eq)⟩ ((dvd x s o).mul .rfl)
  have t (a b) : Tame (P x) a b := let ⟨C, l⟩ := bound a; .of_le (d x).differentiableOn C 0 fun s m => by simpa using l x s m.1
  refine ⟨γ, diff.mono fun s m => one_half_pos.trans_le m.1, fun s m => lines x γ (.quotient diff eq (tame x 0)
    (fun _ => (tame_mirror (t ..) fun _ _ => d x _).mul (tame_mirror (tame ..) fun _ _ => entire x _))
    (low.frequently.mono fun _ => .imp fun _ h => ⟨h.1, h.2 x⟩) one_half_pos) ?_ s ⟨m.1, m.2.trans big.le⟩, fun s m => eq s (one_half_pos.trans m.1)⟩
  rintro s (o | o)
  · have up : Tendsto (fun t : ℝ => s + t * I) (𝓝[≠] 0) (𝓝[≠] s) := .inf (Continuous.tendsto' (by fun_prop) _ _ (by simp)) (by simp)
    rw [eq_of_near (differentiableAt_right diff (by linarith)).continuousAt.norm (d x s).continuousAt.norm]
    · simp [o, le x s (by linarith)]
    refine (up.frequently ((up.eventually (eventually_ne (entire x) ne s)).frequently.mono fun t n => ?_)).filter_mono nhdsWithin_le_nhds
    have o : (s + t * I).re = 1 / 2 := by simpa using o
    simpa only [norm_mul, norm_mirror, one_sub_conj o, mul_left_inj' (norm_ne_zero_iff.2 n)] using congr(‖$(eq (s + t * I) (by linarith))‖).symm
  · grw [← le_max_right, div_mul_eq_mul_div, le_div_iff₀ pos, ge x s o, ← norm_mul, ← eq s (by linarith), mul_assoc, o]
    exact norm_mul_le_of_le ((norm_mirror _).trans_le (le _ _ (by simp [o]))) (far x s o)

end Automorphic.Adjoint.Clears
