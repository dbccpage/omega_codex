import Gln.GaussianModel.SteinbergRankThree.Automorphic.Defs
import Gln.GaussianModel.RankTwo.Automorphic.Ideals.Counting

noncomputable section

namespace SteinbergRankThree.Analysis.Rankin

open NumberField Filter Finset MeasureTheory Real
open Automorphic (mem_ideals ideals_mono ideals_eq_empty absNorm_pos)
open scoped Classical

variable {F : Type} [Field F] [NumberField F] (a : Ideal (𝓞 F) → ℂ) {x y s l θ μ C : ℝ} {𝔫 : Ideal (𝓞 F)}

def upTo (x : ℝ) : ℝ := mass (exp x) a

def Growth (θ : ℝ) : Prop := ∃ C ≥ 0, ∀ x, upTo a x ≤ C * exp (θ * x)

def term (s : ℝ) (𝔫 : Ideal (𝓞 F)) : ℝ := ‖a 𝔫‖ ^ 2 / (𝔫.absNorm : ℝ) ^ (1 + s)

theorem term_nonneg (s 𝔫) : 0 ≤ term a s 𝔫 := by unfold term; positivity

theorem upTo_nonneg (x) : 0 ≤ upTo a x := by unfold upTo mass; positivity

variable {a}

@[gcongr] theorem upTo_mono (h : x ≤ y) : upTo a x ≤ upTo a y :=
  sum_le_sum_of_subset_of_nonneg (ideals_mono (exp_le_exp.2 h)) fun _ _ _ => by positivity

theorem upTo_neg (h : x < 0) : upTo a x = 0 := by simp [upTo, mass, ideals_eq_empty (exp_lt_one_iff.2 h)]

theorem mem_ideals_exp (h : 𝔫 ≠ ⊥) : 𝔫 ∈ ideals F (exp x) ↔ log 𝔫.absNorm ≤ x := by
  simp [mem_ideals, h, log_le_iff_le_exp (absNorm_pos h)]

variable (a) in
theorem hasSum_upTo (x) : HasSum (fun 𝔫 => if log 𝔫.absNorm ≤ x then ‖a 𝔫‖ ^ 2 / 𝔫.absNorm else 0) (upTo a x) :=
  (hasSum_subtype_iff_indicator.1 ((ideals F (exp x)).hasSum fun 𝔫 => ‖a 𝔫‖ ^ 2 / 𝔫.absNorm)).congr_fun fun 𝔫 => by
    by_cases h : 𝔫 = ⊥ <;> simp [Set.indicator, h, mem_ideals_exp]

theorem growth_of_eventually (p : 0 ≤ θ) (h : ∀ᶠ x in atTop, upTo a x ≤ C * exp (θ * x)) : Growth a θ := by
  obtain ⟨y, h⟩ := eventually_atTop.1 h
  have := upTo_nonneg a y
  refine ⟨max C (upTo a y), by positivity, fun x => ?_⟩
  obtain n | n := lt_or_ge x 0
  · rw [upTo_neg n]; positivity
  obtain l | l := le_total y x
  · grw [h x l, ← le_max_left]
  · grw [← one_le_exp (by positivity), mul_one, ← le_max_right, l]

theorem lintegral_exp (p : 0 < s) (z : 0 ≤ C) (x) : ∫⁻ y, (Set.Ici x).indicator (fun y => .ofReal (C * exp (-s * y))) y = .ofReal (C * exp (-s * x) / s) := by
  rw [lintegral_indicator measurableSet_Ici, ← restrict_Ioi_eq_restrict_Ici, ← ofReal_integral_eq_lintegral_ofReal
    ((integrableOn_exp_mul_Ioi (by simpa) x).const_mul C) (.of_forall fun _ => by positivity), integral_const_mul, integral_exp_mul_Ioi (by simpa),
    neg_div_neg_eq, mul_div_assoc]

variable (a) in
theorem laplace (p : 0 < s) (q : 0 < l) : ∑' 𝔫, .ofReal (term a (l * s) 𝔫) = ∫⁻ y, .ofReal (s * exp (-s * y) * upTo a (y / l)) := by
  have : Countable (𝓞 F) := (RingOfIntegers.basis F).repr.injective.countable
  have : Countable (Ideal (𝓞 F)) := Function.Surjective.countable (f := fun s : Finset (𝓞 F) => Ideal.span s) IsNoetherian.noetherian
  have e (𝔫 : Ideal (𝓞 F)) : term a (l * s) 𝔫 = s * (‖a 𝔫‖ ^ 2 / 𝔫.absNorm) * exp (-s * (l * log 𝔫.absNorm)) / s := by
    by_cases h : 𝔫 = ⊥
    · simp [term, h, show 1 + l * s ≠ 0 by positivity]
    rw [term, rpow_add (absNorm_pos h), rpow_one, rpow_def_of_pos (absNorm_pos h), neg_mul, exp_neg]; field_simp
  simp (disch := positivity) only [e, ← lintegral_exp]
  rw [← lintegral_tsum fun _ => (Measurable.indicator (by fun_prop) measurableSet_Ici).aemeasurable]
  refine lintegral_congr fun y => ?_
  have h := (hasSum_upTo a (y / l)).mul_left (s * exp (-s * y))
  rw [← h.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) h.summable]
  refine tsum_congr fun 𝔫 => ?_
  simp only [Set.indicator, Set.mem_Ici, le_div_iff₀' q]
  split_ifs <;> simp [mul_right_comm]

theorem laplace_le (p : 0 < s) (q : 0 < l) (lt : θ < s) (m : 0 ≤ μ) (z : 0 ≤ C) (h : ∀ y ≥ 0, upTo a (y / l) ≤ μ * upTo a y + C * exp (θ * y)) :
    ∑' 𝔫, .ofReal (term a (l * s) 𝔫) ≤ .ofReal μ * ∑' 𝔫, .ofReal (term a s 𝔫) + ENNReal.ofReal (s * C / (s - θ)) := by
  have e := laplace a p one_pos
  have f := lintegral_exp (sub_pos.2 lt) (mul_nonneg p.le z) 0
  simp only [one_mul, div_one, mul_zero, exp_zero, mul_one] at e f
  rw [laplace a p q, e, ← f, ← lintegral_const_mul' _ _ (by simp), ← lintegral_add_right _ (.indicator (by fun_prop) measurableSet_Ici)]
  gcongr with y
  obtain n | n := lt_or_ge y 0
  · simp [upTo_neg (div_neg_of_neg_of_pos n q)]
  grw [Set.indicator_of_mem (Set.mem_Ici.2 n), ← ENNReal.ofReal_mul m, ← ENNReal.ofReal_add_le, h y n,
    show -(s - θ) * y = -s * y + θ * y by ring, exp_add]
  exact le_of_eq (by congr 1; ring)

theorem Growth.summable (h : Growth a θ) (p : 0 < s) (lt : θ < s) : Summable (term a s) := by
  obtain ⟨C, z, h⟩ := h
  have := laplace_le (a := a) p one_pos lt le_rfl z fun y _ => by simpa using h y
  simpa [term_nonneg] using ENNReal.summable_toReal (ne_top_of_le_ne_top (by simp) this)

theorem tsum_term_le (sum : ∀ s > 0, Summable (term a s)) (q : 0 < l) (m : 0 ≤ μ) (h : ∀ᶠ y in atTop, upTo a (y / l) ≤ μ * upTo a y) :
    ∃ C, ∀ s > 0, ∑' 𝔫, term a (l * s) 𝔫 ≤ μ * ∑' 𝔫, term a s 𝔫 + s * C := by
  obtain ⟨x, h⟩ := eventually_atTop.1 h
  have := upTo_nonneg a (x / l)
  refine ⟨upTo a (x / l) * exp x, fun s p => ?_⟩
  have z := tsum_nonneg (L := .unconditional _) (term_nonneg a s)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul m,
    ENNReal.ofReal_tsum_of_nonneg (term_nonneg a _) (sum _ (by positivity)), ENNReal.ofReal_tsum_of_nonneg (term_nonneg a _) (sum _ p)]
  refine (laplace_le (θ := -1) (C := upTo a (x / l) * exp x) p q (by linarith) m (by positivity) fun y _ => ?_).trans
    (by grw [div_le_self (b := s - -1) (by positivity) (by linarith)])
  have := upTo_nonneg a y
  obtain le | le := le_total x y
  · exact le_add_of_le_of_nonneg (h y le) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (by grw [mul_assoc, ← exp_add, ← one_le_exp (by linarith), mul_one, le])

end SteinbergRankThree.Analysis.Rankin
