import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.MixingChain.LovaszExtension.Basic
noncomputable section
namespace SteinbergRankThree.Isogeny.GaussianMixingBounds
open MeasureTheory ProbabilityTheory Finset Function Questions
open Maass.HardSubspace₂.Permutations (gauss key key_lt key_injective integral_dot_mul integral_dot_mul_nonpos meanPos meanPos_pos integral_max_gauss)
variable {A ν μ : Type} [Fintype A] [Fintype ν] [Fintype μ] {w : Set A → ℝ}

namespace Questions
theorem integral_restrict {e : μ → ν} (i : e.Injective) {f : (μ → ℝ) → ℝ} (m : Modest f) : ∫ x, f (fun k => x (e k)) ∂gauss ν = ∫ x, f x ∂gauss μ := by
  have := (iIndepFun_iff_map_fun_eq_pi_map fun k => (measurable_pi_apply (e k)).aemeasurable).1
    ((iIndepFun_pi (μ := fun _ : ν => gaussianReal 0 1) fun _ => aemeasurable_id).precomp i)
  rw [← integral_map (Measurable.aemeasurable (by fun_prop)) m.1.aestronglyMeasurable, this]; congr with k : 1
  exact (measurePreserving_eval (fun _ => gaussianReal 0 1) (e k)).map_eq

def tilt (w : Set A → ℝ) (y : A → ν → ℝ) (k : ν) : ℝ := ∑ a, y a k * ∫ x, x k * gain w (y · ⬝ᵥ x) a ∂gauss ν

@[fun_prop] theorem modest_dot (v : ν → ℝ) : Modest fun x => v ⬝ᵥ x := by unfold dotProduct; fun_prop

theorem sum_tilt (y : A → ν → ℝ) (e : μ → ν) : ∑ k, tilt w y (e k) = ∫ x, ∑ a, (∑ k, y a (e k) * x (e k)) * gain w (y · ⬝ᵥ x) a ∂gauss ν := by
  simp only [tilt, sum_mul, mul_assoc, ← integral_const_mul]
  rw [sum_comm, integral_finsetSum _ fun _ _ => by modest]; exact sum_congr rfl fun _ _ => (integral_finsetSum _ fun _ _ => by modest).symm
end Questions

namespace IsWidth
variable (h : IsWidth w)
include h

omit [Fintype A] in theorem whole : w .univ = 0 := by rw [← h.compl]; simp [h.empty]

omit [Fintype A] in theorem nonneg (S) : 0 ≤ w S := by simpa [h.empty, h.whole, h.compl] using h.submodular S Sᶜ

omit [Fintype A] in theorem lovasz_nonneg (c) : 0 ≤ lovasz w c := integral_nonneg fun _ => h.nonneg _

omit [Fintype A] in theorem marginal {S T : Set A} {a} (l : S ⊆ T) (n : a ∉ T) : w (insert a T) - w T ≤ w (insert a S) - w S := by
  have := h.submodular (insert a S) T
  rw [Set.insert_union, Set.union_eq_right.2 l, Set.insert_inter_of_notMem n, Set.inter_eq_left.2 l] at this; linarith

theorem gain_le_gain {c c' : A → ℝ} {a} (l : ∀ b, c a - c b ≤ c' a - c' b) : gain w c a ≤ gain w c' a :=
  h.marginal (fun b => by simp only [key_lt]; grind) (by simp)

theorem sum_gain_le (c) (s : Finset A) : ∑ a ∈ s, gain w c a ≤ w s := by
  classical
  induction s using Finset.induction_on_min_value (key c) with
  | empty => simp [h.empty]
  | insert a s n l ih =>
    have : gain w c a ≤ _ := h.marginal (S := s) (fun b k => (l b k).lt_of_ne' ((key_injective c).ne (ne_of_mem_of_not_mem k n))) (by simp)
    rw [sum_insert n, coe_insert]; linarith

theorem abs_sum_gain_le (c) (s : Finset A) : |∑ a ∈ s, gain w c a| ≤ w s := by
  classical
  have := h.sum_gain_le c sᶜ
  rw [coe_compl, h.compl] at this
  exact abs_le.2 ⟨by linarith [sum_compl_add_sum s (gain w c), sum_gain h.empty h.whole c], h.sum_gain_le c s⟩

theorem abs_le_lovasz (c c' : A → ℝ) : |∑ a, c a * gain w c' a| ≤ lovasz w c := by
  rw [← integral_sum_between]
  refine norm_integral_le_of_norm_le (G := ℝ) (integrable_level h.empty h.whole c) (.of_forall fun t => ?_)
  rw [sum_between h.empty h.whole]; simpa using h.abs_sum_gain_le c' {a | t ≤ c a}

theorem lovasz_sum_le (c : μ → A → ℝ) : lovasz w (fun a => ∑ j, c j a) ≤ ∑ j, lovasz w (c j) := by
  rw [lovasz_eq h.empty h.whole]; simp only [sum_mul]; rw [sum_comm]; exact sum_le_sum fun _ _ => le_of_abs_le (h.abs_le_lovasz ..)

theorem convex (c : ℝ → A → ℝ) (e : ∀ t a, c t a = c 0 a + t * (c 1 a - c 0 a)) {t r : ℝ} (l : |t| ≤ |r|) :
    lovasz w (c t) + lovasz w (c (-t)) ≤ lovasz w (c r) + lovasz w (c (-r)) := by
  obtain ⟨p, q, k⟩ : ∃ p q : ℝ → ℝ, ∀ r t, ∑ a, c r a * gain w (c t) a = p t + r * q t :=
    ⟨fun t => ∑ a, c 0 a * gain w (c t) a, fun t => ∑ a, (c 1 a - c 0 a) * gain w (c t) a, fun r t => by
      simp only [e r, add_mul, sum_add_distrib, mul_sum, mul_assoc]⟩
  have u r t := k r t ▸ le_of_abs_le (h.abs_le_lovasz (c r) (c t))
  rw [lovasz_eq h.empty h.whole (c t), lovasz_eq h.empty h.whole (c (-t)), k, k]
  have : |t * (q t - q (-t))| ≤ |r * (q t - q (-t))| := by rw [abs_mul, abs_mul]; gcongr ?_ * _
  rcases le_abs.1 (le_of_abs_le this) with v | v <;> linarith [u r t, u r (-t), u (-r) t, u (-r) (-t)]

theorem exists_graph [DecidableEq A] (y : A → ν → ℝ) {z : A → ν} (own : ∀ b a, y a (z b) = if a = b then 1 else 0) :
    ∃ p : A → A → ℝ, (∀ a b, a ≠ b → 0 ≤ p a b) ∧ ∀ k, 2 * tilt w y k = ∑ a, ∑ b, p a b * (y a k - y b k) ^ 2 := by
  classical
  let V a k := ∫ x, x k * gain w (y · ⬝ᵥ x) a ∂gauss ν
  have le a v (l : ∀ b, y a ⬝ᵥ v ≤ y b ⬝ᵥ v) : v ⬝ᵥ V a ≤ 0 := by
    rw [dotProduct, ← integral_dot_mul v (by fun_prop) fun _ => abs_gain_le w _ _]
    exact integral_dot_mul_nonpos fun x t p => h.gain_le_gain fun b => by simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; nlinarith [l b]
  have eq a v t (e : ∀ b, y b ⬝ᵥ v = t) : v ⬝ᵥ V a = 0 := (le a v (by simp [e])).antisymm (by simpa using le a (-v) (by simp [e]))
  have row a : ∑ b, V a (z b) = 0 := by simpa [sum_dotProduct] using eq a (∑ b, Pi.single (z b) 1) 1 (by simp [dotProduct_sum, own])
  have col k : ∑ a, V a k = 0 := by rw [← integral_finsetSum _ fun a _ => by modest]; simp [← mul_sum, sum_gain h.empty h.whole]
  have e a k : V a k = ∑ b, y b k * V a (z b) := by
    have := eq a (Pi.single k 1 - ∑ b, y b k • Pi.single (z b) 1) 0 (by simp [dotProduct_sum, own])
    rw [sub_dotProduct, sum_dotProduct, sub_eq_zero] at this; simpa using this
  refine ⟨fun a b => -V a (z b), fun a b n => ?_, fun k => ?_⟩
  · simpa using le a (Pi.single (z b) 1) fun d => by simp only [dotProduct_single, own, n, ite_false, zero_mul]; positivity
  have r a b : -V a (z b) * (y a k - y b k) ^ 2 = 2 * (y a k * (y b k * V a (z b))) - y a k ^ 2 * V a (z b) - y b k ^ 2 * V a (z b) := by ring
  simp only [r, sum_sub_distrib, ← mul_sum, row, ← e]; rw [sum_comm]; simp [← mul_sum, col]; rfl

theorem le_mean (y : A → ν → ℝ) {k S} [DecidablePred (· ∈ S)] (e : ∀ a, y a k = if a ∈ S then 1 else 0) :
    w S * meanPos ≤ ∫ x, lovasz w (y · ⬝ᵥ x) ∂gauss ν := by
  classical
  have := modest_lovasz h.empty h.whole
  rw [← integral_max_gauss k, ← integral_const_mul]
  refine mean_le_of_flip k ((Modest.const _).mul ((Modest.apply k).of_le (by fun_prop) (by simp; grind))) (by fun_prop) fun x => ?_
  have s : ∑ a, y a k * gain w (y · k) a = w S := by
    simp only [e, ite_mul, one_mul, zero_mul, ← sum_filter]; rw [sum_gain_upper h.empty]; simp; simp only [key_lt]; grind
  have u a : y a ⬝ᵥ update x k (-x k) = y a ⬝ᵥ x - 2 * x k * y a k := by
    rw [show update x k (-x k) = x - Pi.single k (2 * x k) by ext; simp only [Pi.sub_apply, Pi.single_apply]; grind]; simp [mul_comm]
  have p := h.abs_le_lovasz (y · ⬝ᵥ x) (y · k)
  have q := h.abs_le_lovasz (y · ⬝ᵥ update x k (-x k)) (y · k)
  conv_lhs at q => simp only [u, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum, s]
  rw [abs_le] at p q; rw [update_self, ← mul_add, max_zero_add_max_neg_zero_eq_abs_self]
  rcases abs_choice (x k) with v | v <;> rw [v] <;> linarith

theorem sudakov_minoration_unit_separation (y : A → ν → ℝ) (far : Pairwise fun a b => 1 ≤ ∑ k, (y a k - y b k) ^ 2) (S) :
    w S * meanPos ≤ 4 * ∫ x, lovasz w (y · ⬝ᵥ x) ∂gauss ν := by
  classical
  have := modest_lovasz h.empty h.whole
  let Y (a : A) : ν ⊕ Option A → ℝ := Sum.elim (y a) fun k => k.elim (if a ∈ S then 1 else 0) fun b => if a = b then 1 else 0
  obtain ⟨p, m, e⟩ := h.exists_graph Y (z := fun b => .inr (some b)) fun _ _ => rfl
  have c : ∑ k, 2 * tilt w Y k ≤ 4 * ∑ k, 2 * tilt w Y (.inl k) := by
    simp only [e]; rw [sum_comm, sum_comm (γ := ν), mul_sum]; refine sum_le_sum fun a _ => ?_
    rw [sum_comm, sum_comm (γ := ν), mul_sum]; refine sum_le_sum fun b _ => ?_
    obtain rfl | n := eq_or_ne a b; · simp
    rw [← mul_sum, ← mul_sum, mul_left_comm]; refine mul_le_mul_of_nonneg_left ?_ (m a b n)
    have u : (Y a (.inr none) - Y b (.inr none)) ^ 2 ≤ 1 := by dsimp [Y]; split_ifs <;> simp
    have z : ∑ d, (Y a (.inr (some d)) - Y b (.inr (some d))) ^ 2 = 1 + 1 := by simp [Y, sub_sq, sum_add_distrib, n]
    have l : 1 ≤ ∑ k, (Y a (.inl k) - Y b (.inl k)) ^ 2 := far n
    rw [Fintype.sum_sum_type, Fintype.sum_option]; linarith
  have u : w S * meanPos ≤ ∑ k, tilt w Y k := by
    rw [sum_tilt Y fun k => k]; exact (h.le_mean Y (k := .inr none) fun _ => rfl).trans_eq (by simp only [lovasz_eq h.empty h.whole]; rfl)
  have v : ∑ k, tilt w Y (.inl k) ≤ ∫ x, lovasz w (y · ⬝ᵥ x) ∂gauss ν := by
    rw [sum_tilt, ← integral_restrict (Sum.inl_injective (β := Option A)) (f := fun x => lovasz w (y · ⬝ᵥ x)) (by fun_prop)]
    exact mean_le fun x => le_of_abs_le (h.abs_le_lovasz ..)
  simp only [← mul_sum] at c; linarith

theorem sudakov_minoration_width (y : A → ν → ℝ) {r : ℝ} (far : 0 < r → Pairwise fun a b => r ^ 2 ≤ ∑ k, (y a k - y b k) ^ 2) (S) :
    w S * meanPos * r ≤ 4 * ∫ x, lovasz w (y · ⬝ᵥ x) ∂gauss ν := by
  have := modest_lovasz h.empty h.whole
  obtain p | p := le_or_gt r 0
  · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (h.nonneg S) meanPos_pos.le) p).trans
      (mul_nonneg (by simp) (integral_nonneg fun _ => h.lovasz_nonneg _))
  rw [← le_div_iff₀ p, mul_div_assoc, ← integral_div]
  refine (h.sudakov_minoration_unit_separation (fun a k => y a k / r) (fun a b n => ?_) S).trans (mul_le_mul_of_nonneg_left (mean_le fun x => ?_) (by simp))
  · simp only [← sub_div, div_pow, ← sum_div]; exact (one_le_div (by positivity)).2 (far p n)
  rw [lovasz_eq h.empty h.whole]; simp only [dotProduct, div_mul_eq_mul_div, ← sum_div]; gcongr; exact le_of_abs_le (h.abs_le_lovasz ..)
