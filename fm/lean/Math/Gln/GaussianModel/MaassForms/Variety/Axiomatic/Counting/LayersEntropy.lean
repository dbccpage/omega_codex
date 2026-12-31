import Gln.GaussianModel.MaassForms.Variety.Degree.SystemHeight
import Gln.GaussianModel.MaassForms.Variety.Axiomatic.Counting.MultiplicityDistribution

namespace Maass.Varieties.Printed.Counting
open GaussianFoundations GaussianFoundations.Galois Lin.Sub MeasureTheory Filter Topology Set Hulls Real
noncomputable section

variable {Ω : Lin} [Tensor Ω] {k F : SubField Ω} {X V K : Sys Ω} {P : ℕ → Sys Ω} {m : ℕ} {Λ ε : ℝ} {φ : ℝ → ℝ}

def Pieces (k : SubField Ω) (X : Sys Ω) (m : ℕ) (P : ℕ → Sys Ω) : Prop := ∃ (C : ℕ → Ω.Sub Unit) (A : _),
  (∀ l, k (C l) ∧ C (l + 1) ≤ C l) ∧ C m = ⊥ ∧ sys (C 0) A = X ∧ (fun l => sys (C l) (A ⊔ C (l + 1))) = P

namespace Pieces
variable (c : Pieces k X m P)
include c

theorem source (l) : k (P l).source := by obtain ⟨C, A, h, -, -, rfl⟩ := c; simpa using (h l).1
theorem whole : k X.source := by obtain ⟨C, A, h, -, rfl, -⟩ := c; simpa using (h 0).1

theorem «over» (x : X.Over k F) (le : k ≤ F) {l} (p : 0 < (P l).rank) : (P l).Over k F := by
  refine ⟨c.source l, ?_, p⟩
  obtain ⟨C, A, h, -, rfl, rfl⟩ := c
  exact Sys.kernel_mem_sys.2 (Class.sup _ (Sys.over_sys.1 x).2.1 (le (h _).1))

theorem sum_rank : ∑ l ∈ .range m, (P l).rank = X.rank := by
  obtain ⟨C, A, h, z, rfl, rfl⟩ := c
  simp [sum_excess_chain_eq_sub fun l _ => (h l).2, z]

theorem sum_raw_mul_le (V : Sys Ω) (l : 0 ≤ Λ) : ∑ l ∈ .range m, (P l * V).raw k Λ ≤ (X * V).raw k Λ := by
  obtain ⟨C, A, h, z, rfl, rfl⟩ := c
  exact (Sys.sum_raw_sys_mul_le_sub (fun l _ => (h _).1) l (fun l _ => (h l).2) A V).trans (sub_le_self _ (Sys.unnormalised_nonneg l))

theorem sum_tilt (h : Height k F) (x : X.Over k F) (l : 0 ≤ Λ) : ∑ l ∈ .range m, (P l).rank * h.tilt (P l) Λ ≤ X.rank * h.tilt X Λ := by
  obtain ⟨C, A, u, z, rfl, rfl⟩ := c
  have := Finset.sum_le_sum (s := .range m) fun j _ => le_sub_iff_add_le'.2 (h.tilt_pieces (u j).1 (Sys.over_sys.1 x).2.1 (u _).1 (u j).2 l)
  rw [Finset.sum_range_sub' fun j => exc (C j) A * h.tilt (sys (C j) A) Λ] at this
  simpa [z, excess_eq_zero₂.2 (bot_le (a := A))] using this

theorem sum_integral [Complete Ω] (v : k V.source) (g : Gain φ) : ∑ l ∈ .range m, ∫ x, φ x ∂law k (P l * V) ≤ ∫ x, φ x ∂law k (X * V) := by
  have p (l) := Sys.source_mem_mul (c.source l) v
  have x := Sys.source_mem_mul c.whole v
  have e (Λ) (l : 0 ≤ Λ) : ∫ x, min x Λ ∂(∑ l ∈ .range m, law k (P l * V)) = ∑ l ∈ .range m, (P l * V).raw k Λ := by
    simp only [integral_finsetSum_measure fun _ _ => integrable_min .., integral_min_law (p _) l]
  rw [← integral_finsetSum_measure fun _ _ => g.integrable _]
  refine g.integral_le _ _ ?_ fun Λ l => by rw [e Λ l, integral_min_law x l]; exact c.sum_raw_mul_le V l
  simpa [← integral_min_law (p _), integral_min_of_le_one, law_univ (p _), law_univ x, ← Finset.sum_mul, c.sum_rank] using e 1 zero_le_one

end Pieces

variable [Complete Ω]

theorem law_eq_zero (x : k X.source) (z : X.rank = 0) : law k X = 0 :=
  Measure.measure_univ_eq_zero.1 ((measureReal_eq_zero_iff).1 ((law_univ x).trans z))

theorem rank_mul_mean (x : k X.source) (φ : ℝ → ℝ) : X.rank * mean k X φ = ∫ x, φ x ∂law k X := by
  by_cases z : X.rank = 0
  exacts [by simp [z, law_eq_zero x z], mul_div_cancel₀ _ z]

theorem lemma_14_3_pieces (c : Pieces k X m P) (v : V.Over k F) (g : Gain φ) :
    ∑ l ∈ .range m, (P l).rank * mean k (P l * V) φ ≤ X.rank * mean k (X * V) φ := by
  refine le_of_mul_le_mul_right ?_ v.3
  simpa only [← rank_mul_mean (Sys.source_mem_mul (c.source _) v.1), ← rank_mul_mean (Sys.source_mem_mul c.whole v.1), Sys.rank_mul,
    mul_right_comm _ V.rank, Finset.sum_mul] using c.sum_integral v.1 g

theorem lemma_14_3_mul (r : k.Rich) (x : k X.source) (v : V.Over k F) (g : Gain φ) : mean k X φ ≤ mean k (X * V) φ := by
  have y := Sys.source_mem_mul x v.1
  rw [mean, mean, Sys.rank_mul, ← mul_div_mul_right _ _ v.3.ne']
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg X.rank_nonneg v.3.le)
  simpa [v.3.le, mul_comm] using g.integral_le (ENNReal.ofReal V.rank • law k X) (law k (X * V)) (by simp [law_univ x, law_univ y, v.3.le, mul_comm V.rank])
    fun Λ l => by simpa [integral_min_law x l, integral_min_law y l, v.3.le, mul_comm V.rank] using Sys.unnormalizedHull_le_mul r x v.1 l

def ent (k : SubField Ω) (X : Sys Ω) : ℝ := mean k X log

theorem eq_14_3 (x : X.Over k F) : IntegrableOn (fun Λ => X.hull k Λ / Λ ^ 2) (Ioi 1) ∧ ent k X = (∫ Λ in Ioi 1, X.hull k Λ / Λ ^ 2) - 1 := by
  have e : EqOn (fun Λ => (∫ x, min x Λ ∂law k X) / Λ ^ 2 / X.rank) (fun Λ => X.hull k Λ / Λ ^ 2) (Ioi 1) := fun Λ (l : 1 < Λ) => by
    simp only [integral_min_law x.1 (zero_le_one.trans l.le), Sys.hull_eq_div, div_right_comm]
  refine ⟨IntegrableOn.congr_fun ((integral_hull _).1.div_const _) e measurableSet_Ioi, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_Ioi e, integral_div, (integral_hull _).2, law_univ x.1, add_div, div_self x.3.ne', ent, mean]; ring

theorem eq_14_4 {n : ℝ} (x : X.Over k F) (s : K.IsSub k X) (share : K.rank = ε * X.rank) (n1 : 1 ≤ n) (corank : X.size - K.size ≤ n * X.rank) :
    ent k X ≤ 1 + log n + ε * log (X.size / X.rank) := by
  have r := x.3
  have e0 : 0 ≤ ε := nonneg_of_mul_nonneg_left (share ▸ K.rank_nonneg) r
  have e1 : ε ≤ 1 := by nlinarith [s.rank_le]
  have b1 : 1 ≤ X.size / X.rank := (one_le_div r).2 X.rank_le_size
  have le {Λ} (l : 0 ≤ Λ) : X.hull k Λ ≤ min n Λ + min (X.size / X.rank) (ε * Λ) := by
    have : X.hull k Λ ≤ n + ε * Λ := (div_le_iff₀ r).2 ((s.cost_raw_le_size_sub_add_mul_rank l).trans (by rw [share]; linarith))
    have := x.hull_le l; have := X.hull_le_size (k := k) l; have := mul_nonneg e0 l
    grind
  generalize X.size / X.rank = b at b1 le
  obtain ⟨c, c1, e, h⟩ : ∃ c, 1 ≤ c ∧ (∀ Λ, min b (ε * Λ) = ε * min c Λ) ∧ ε * (1 + log c) ≤ 1 + ε * log b := by
    obtain rfl | p := e0.eq_or_lt
    · exact ⟨1, le_rfl, by simpa using zero_le_one.trans b1, by simp⟩
    refine ⟨b / ε, (one_le_div p).2 (e1.trans b1), fun Λ => by rw [mul_min_of_nonneg _ _ e0, mul_div_cancel₀ _ p.ne'], ?_⟩
    rw [log_div (by positivity) p.ne']
    linear_combination ε * one_sub_inv_le_log_of_pos p + mul_inv_cancel₀ p.ne'
  have := setIntegral_mono_on (eq_14_3 x).1 ((integrableOn_min n1).fun_add ((integrableOn_min c1).const_mul ε)) measurableSet_Ioi fun Λ (l : 1 < Λ) => by
    linear_combination (le (zero_le_one.trans l.le) + e Λ) / Λ ^ 2
  rw [integral_add (integrableOn_min n1) ((integrableOn_min c1).const_mul ε), integral_const_mul, integral_min_div n1, integral_min_div c1] at this
  linarith [(eq_14_3 x).2]

theorem exists_layers (x : k X.source) {q : ℝ} (q1 : 1 ≤ q) (m : ℕ) : ∃ P, Pieces k X (m + 1) P ∧ (∀ l ≤ m, Above k (q ^ l) (P l)) ∧
    (∀ l < m, (P l).rank = (law k X).real (Ico (q ^ l) (q ^ (l + 1)))) ∧ (P m).rank = (law k X).real (Ici (q ^ m)) := by
  obtain ⟨N, A, rfl⟩ := X.exists_rep
  rw [Sys.source_mem_sys] at x
  have p (l : ℕ) : 0 ≤ q ^ l := by positivity
  have u (l : ℕ) := pow_le_pow_right₀ q1 l.le_succ
  have le (l) := minimiser_mono (A := A) x x (p l) (u l) le_rfl le_rfl
  refine ⟨_, ⟨fun l => if l ≤ m then minimiser k (q ^ l) N A else ⊥, A, fun l => ⟨?_, ?_⟩, by simp, by simp [minimiser_of_le_one x], rfl⟩,
    fun l h => ?_, fun l h => ?_, by simp [law_Ici x (p m)]⟩
  · dsimp only; split_ifs; exacts [(isMinimiser x (p l) A).mem, Class.bot _]
  · dsimp only; split_ifs; exacts [le l, by omega, bot_le, bot_le]
  · simpa only [h, ite_true] using above_minimiser (isMinimiser x (p l) A) le_sup_left
  · rw [← Ici_sdiff_Ici, measureReal_sdiff (Ici_subset_Ici.2 (u l)) measurableSet_Ici]
    simp [h, h.le, law_Ici x (p _), exc_sup_eq_sub_of_le (le l)]

theorem exists_fine_layers (x : X.Over k F) (e : 0 < ε) : ∃ (m : ℕ) (P : _) (p : ℕ → ℝ), Pieces k X m P ∧ (∀ l < m, 0 < p l ∧ Above k (p l) (P l)) ∧
    ∑ l ∈ .range m, (P l).rank * (p l)⁻¹ ≤ X.rank * (mean k X (·⁻¹) + ε) ∧ X.rank * (ent k X - ε) ≤ ∑ l ∈ .range m, (P l).rank * log (p l) := by
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (mul_pos x.3 e) (∫ x, x ∂law k X)
  obtain ⟨m, big⟩ := pow_unbounded_of_one_lt δ⁻¹ (lt_add_of_pos_right 1 d)
  have q1 : 1 ≤ 1 + δ := by linarith
  obtain ⟨P, c, a, u, v⟩ := exists_layers x.1 q1 m
  have sum {f : ℝ → ℝ} (i : Integrable f (law k X)) (h : ∀ p x, 0 < p → 1 ≤ x → p⁻¹ ≤ x⁻¹ + δ → f p ≤ f x + δ * x) :
      ∑ l ∈ .range (m + 1), (P l).rank * f ((1 + δ) ^ l) ≤ ∫ x, f x ∂law k X + X.rank * ε := by
    have j : Integrable (fun x => f x + δ * x) (law k X) := i.add (IsMult.integrable.const_mul δ)
    let G (l : ℕ) := ∫ x in Ici ((1 + δ) ^ l), f x + δ * x ∂law k X
    have a : (P m).rank * f ((1 + δ) ^ m) ≤ G m := v ▸ setIntegral_ge_of_const_le measurableSet_Ici (by simp)
      (fun x l => h _ _ (by positivity) ((one_le_pow₀ q1).trans l) (le_add_of_nonneg_of_le (inv_nonneg.2 (le_trans (by positivity) l))
        (inv_le_of_inv_le₀ d big.le))) j.integrableOn
    have b (l) (lt : l ∈ Finset.range m) : (P l).rank * f ((1 + δ) ^ l) ≤ G l - G (l + 1) := by
      rw [u l (by simpa using lt), ← setIntegral_sdiff measurableSet_Ici j.integrableOn (Ici_subset_Ici.2 (pow_le_pow_right₀ q1 l.le_succ)), Ici_sdiff_Ici]
      refine setIntegral_ge_of_const_le measurableSet_Ico (by simp) (fun x ⟨lo, hi⟩ => ?_) j.integrableOn
      have x1 := (one_le_pow₀ q1).trans lo
      refine h _ _ (by positivity) x1 (le_trans (b := (1 + δ) / x) ?_ ?_)
      · rw [pow_succ] at hi; field_simp; linarith
      · rw [add_div, one_div]; gcongr; exact div_le_self d.le x1
    have z : G 0 = ∫ x, f x ∂law k X + δ * ∫ x, x ∂law k X := by
      simp only [G, pow_zero]
      rw [Measure.restrict_eq_self_of_ae_mem (s := Ici 1) (ae_one_le _), integral_add i (IsMult.integrable.const_mul δ), integral_const_mul]
    rw [Finset.sum_range_succ]
    linarith [(Finset.sum_le_sum b).trans_eq (Finset.sum_range_sub' G m)]
  refine ⟨_, P, fun l => (1 + δ) ^ l, c, fun l h => ⟨by positivity, a l (by omega)⟩, ?_, ?_⟩
  · rw [mul_add, rank_mul_mean x.1]
    exact sum (f := (·⁻¹)) (by simpa using integrable_div (law k X) 1) fun p x _ l h => by nlinarith
  · have := sum (integrable_log _).fun_neg fun p x p0 l h => by
      have x0 : 0 < x := by positivity
      linear_combination log_le_sub_one_of_pos (div_pos x0 p0) - log_div x0.ne' p0.ne' + x * h + mul_inv_cancel₀ x0.ne'
    simp only [mul_neg, Finset.sum_neg_distrib, integral_neg] at this
    rw [← rank_mul_mean x.1] at this
    rw [ent]; linarith

end
end Maass.Varieties.Printed.Counting
