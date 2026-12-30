import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Exp

namespace RankTwoForms.Planes.WordFlags
open Finset Filter Topology

theorem amplify {X H : Type*} [Fintype H] {P : (X → ℝ) → Prop} (zero : P 0) (one : P 1) (mem : ∀ {f}, P f → ∀ x, f x ∈ Set.Icc 0 1)
    (mul : ∀ {f g}, P f → P g → P (f * g) ∧ P (f + g - f * g)) {f : H → X → ℝ} (h : ∀ e, P (f e)) {a b δ : ℝ} (p : 0 ≤ a) (l : a < b) (d : 0 < δ) :
    ∃ g, P g ∧ ∀ x, ((∃ e, b ≤ f e x) → 1 - δ ≤ g x) ∧ ((∀ e, f e x ≤ a) → g x ≤ δ) := by
  classical
  rcases lt_or_ge 1 b with u | u
  · exact ⟨0, zero, fun x => ⟨fun ⟨e, k⟩ => by linarith [(mem (h e) x).2], fun _ => d.le⟩⟩
  have q := p.trans_lt l
  let All : Submonoid (X → ℝ) := ⟨⟨{f | P f}, fun f g => (mul f g).1⟩, one⟩
  let Any : Submonoid (X → ℝ) := ⟨⟨{f | P (1 - f)}, fun f g => (congrArg P (by ring)).mp (mul f g).2⟩, by simpa⟩
  obtain ⟨k, small⟩ := ((((tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg p q.le) ((div_lt_one q).2 l)).div_const δ).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one p (l.trans_le u))).const_mul (Fintype.card H : ℝ) |>.eventually_le_const (u := δ) (by simpa)).exists
  have m (e x) : f e x ^ k ∈ Set.Icc 0 1 := mem (All.pow_mem (h e) k) x
  let n := ⌈1 / δ / b ^ k⌉₊
  refine ⟨_, Any.prod_mem (t := univ) (f := fun i : H × Fin n => 1 - f i.1 ^ k) fun i _ => ?_, fun x => ?_⟩
  · exact (congrArg P (sub_sub_cancel ..)).mpr (All.pow_mem (h i.1) k)
  simp only [Pi.sub_apply, Pi.one_apply, prod_apply, Pi.pow_apply, sub_le_sub_iff_left]
  have key (s : Finset (H × Fin n)) : 0 ≤ ∏ i ∈ s, (1 - f i.1 x ^ k) ∧ 1 - ∏ i ∈ s, (1 - f i.1 x ^ k) ≤ ∑ i ∈ s, f i.1 x ^ k ∧
      (∏ i ∈ s, (1 - f i.1 x ^ k)) * (1 + ∑ i ∈ s, f i.1 x ^ k) ≤ 1 := by
    induction s using Finset.cons_induction with
    | empty => simp
    | cons i s _ ih =>
      obtain ⟨a, b, c⟩ := ih
      obtain ⟨y, z⟩ := m i.1 x
      have := mul_nonneg a (sum_nonneg (s := s) fun i _ => (m i.1 x).1)
      rw [prod_cons, sum_cons]
      exact ⟨mul_nonneg (sub_nonneg.2 z) a, by nlinarith, by nlinarith [mul_nonneg a (mul_nonneg y y)]⟩
  obtain ⟨r, s, t⟩ := key univ
  refine ⟨fun ⟨e, big⟩ => ?_, fun low => s.trans (le_trans ?_ small)⟩
  · have : 1 / δ ≤ ∑ i : H × Fin n, f i.1 x ^ k := by
      grw [Fintype.sum_prod_type_right, ← sum_le_sum fun _ _ => single_le_sum (fun e _ => (m e x).1) (mem_univ e), ← big]
      simpa [n] using (div_le_iff₀ (pow_pos q k)).1 (Nat.le_ceil (1 / δ / _))
    rw [div_le_iff₀ d] at this; nlinarith
  · grw [sum_le_sum fun i _ => pow_le_pow_left₀ (mem (h i.1) x).1 (low i.1) k]
    simp only [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, n]
    grw [(Nat.ceil_lt_add_one (by positivity)).le, div_pow]; exact le_of_eq (by ring)

end RankTwoForms.Planes.WordFlags
