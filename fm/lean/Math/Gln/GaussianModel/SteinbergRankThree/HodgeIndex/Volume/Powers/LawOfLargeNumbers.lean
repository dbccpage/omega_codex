import Gln.GaussianModel.MaassForms.Variety.Order.LargeNumbers

namespace SteinbergRankThree.Hodge.Power
open Maass.Varieties.Order Finset Filter Topology

variable {α : Type} [Fintype α] [DecidableEq α] {p q c : α → ℝ} {g : (α → ℕ) → ℝ} {e e' : α → ℕ}

theorem large_numbers (hp : IsLaw p) (hq : IsLaw q) {η Λ γ : ℝ} (mono : Monotone g) (bd : ∀ v, g v ∈ Set.Icc 0 Λ)
    (l : ∀ v, draw q g v ≤ draw p g v + η) (r : ℕ) (g0 : 0 < γ) (hi : ∀ a, p a = 0 ∨ r * p a + γ ≤ e a)
    (lo : ∀ a, e' a = 0 ∨ e' a + γ ≤ r * q a) : g e' ≤ g e + r * η + 2 * (Λ / γ ^ 2 * (Fintype.card α * r)) := by
  classical
  have b0 : 0 ≤ Λ / γ ^ 2 := div_nonneg ((bd 0).1.trans (bd 0).2) (sq_nonneg _)
  have far {x : α → ℝ} (a) (h : γ ≤ |x a|) : Λ ≤ Λ / γ ^ 2 * ∑ a, x a ^ 2 := calc
    _ = Λ / γ ^ 2 * γ ^ 2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left ((sq_le_sq.2 (by rwa [abs_of_pos g0])).trans (single_le_sum (fun a _ => sq_nonneg (x a)) (mem_univ a))) b0
  let π (v : α → ℕ) (a) := if p a = 0 then 0 else v a
  have comm : Function.Commute (draw p) (· ∘ π) := fun g => funext fun v => sum_congr rfl fun b _ => by
    by_cases h : p b = 0
    · simp [h]
    refine congrArg (p b * g ·) (funext fun a => ?_)
    by_cases i : a = b <;> simp [π, h, i]
  have a := draw_sq hp (g := g ∘ π) (A := g e) (c := fun a => r * p a) b0 (fun v => by
    by_cases h : π v ≤ e
    · exact le_add_of_le_of_nonneg (mono h) (by positivity)
    obtain ⟨a, h⟩ := not_forall.1 h
    have z : p a ≠ 0 := fun z => by simp [π, z] at h
    have : (e a : ℝ) < v a := by simpa [π, z] using h
    rw [Function.comp_apply]
    linarith [(bd (π v)).2, (bd e).1, far (x := fun a => v a - r * p a) a (le_abs.2 (.inl (by linarith [(hi a).resolve_left z])))]) r 0
  rw [comm.iterate_left r g] at a
  have b := draw_sq hq (g := -g) (A := -g e') (c := fun a => r * q a) b0 (fun v => by
    by_cases h : e' ≤ v
    · exact le_add_of_le_of_nonneg (neg_le_neg (mono h)) (by positivity)
    obtain ⟨a, h⟩ := not_forall.1 h
    have := Nat.cast_lt (α := ℝ).2 (not_le.1 h)
    rw [Pi.neg_apply]
    linarith [(bd v).1, (bd e').2,
      far (x := fun a => v a - r * q a) a (le_abs.2 (.inr (by linarith [(lo a).resolve_left (Nat.ne_zero_of_lt (not_le.1 h))])))]) r 0
  simp [draw_neg, show π 0 = 0 by ext; simp [π]] at a b
  linarith [draw_compare hp hq l r 0]

theorem walk (z : ∑ a, c a = 0) {t ε : ℝ} (t0 : 0 ≤ t) (l : ∀ a, c a ≤ 0 ∧ e' a ≤ e a ∨ e' a + t * c a < e a) (e0 : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∃ η > 0, ∀ (Λ : ℝ) (g : (α → ℕ) → ℝ), Monotone g → (∀ v, g v ∈ Set.Icc 0 Λ) →
      (∀ v : α → ℕ, -(η * Λ) ≤ ∑ a, c a * g (v + Pi.single a 1)) → g (e' · * j) ≤ g (e · * j) + ε * Λ := by
  obtain ⟨P, p⟩ : ∃ P, ∑ a, (c a)⁺ = P := ⟨_, rfl⟩
  have q : ∑ a, (c a)⁻ = P := by rw [← p, eq_comm, ← sub_eq_zero, ← sum_sub_distrib]; simpa
  obtain rfl | P0 := (p ▸ sum_nonneg fun a _ => posPart_nonneg (c a) : 0 ≤ P).eq_or_lt
  · refine .of_forall fun j => ⟨1, one_pos, fun Λ g m b _ => le_add_of_le_of_nonneg (m fun a => Nat.mul_le_mul_right _ ?_)
      (mul_nonneg e0.le ((b 0).1.trans (b 0).2))⟩
    have := negPart_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun a _ => negPart_nonneg (c a)).1 q a (mem_univ a))
    exact (l a).elim And.right fun h => Nat.cast_le (α := ℝ).1 (by nlinarith)
  have r : Tendsto (fun j : ℕ => (⌊t * P * j⌋₊ : ℝ) / j) atTop (𝓝 (t * P)) :=
    (tendsto_nat_floor_mul_div_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
  obtain ⟨γ, room, g0 : 0 < γ⟩ := (((eventually_all (p := fun a γ => c a ≤ 0 ∧ e' a ≤ e a ∨ γ < e a - e' a - t * P * (c a / P))).2 fun a =>
    (l a).elim (fun h => .of_forall fun _ => .inl h) fun h => (eventually_lt_nhds (a := (0 : ℝ))
      (by rw [mul_assoc, mul_div_cancel₀ _ P0.ne']; linarith)).mono fun _ => .inr).filter_mono nhdsWithin_le_nhds |>.and
        (eventually_mem_nhdsWithin (s := Set.Ioi 0))).exists
  have small := ((r.const_mul (2 * Fintype.card α / γ ^ 2)).div_atTop tendsto_natCast_atTop_atTop).eventually_le_const (half_pos e0)
  have room (a) : ∀ᶠ j : ℕ in atTop, c a ≤ 0 ∧ e' a ≤ e a ∨ γ < e a - e' a - ⌊t * P * j⌋₊ / j * (c a / P) :=
    (room a).elim (fun h => .of_forall fun _ => .inl h) fun h => (((r.mul_const _).const_sub _).eventually_const_lt h).mono fun _ => .inr
  filter_upwards [small, eventually_all.2 room, eventually_gt_atTop 0] with j small room j0
  generalize ⌊t * P * j⌋₊ = r at small room
  obtain ⟨η, h0, lt⟩ := exists_pos_mul_lt (half_pos e0) (r : ℝ)
  refine ⟨η * P, by positivity, fun Λ g m b h => ?_⟩
  have l0 := (b 0).1.trans (b 0).2
  have := large_numbers (p := fun a => (c a)⁺ / P) (q := fun a => (c a)⁻ / P) (g := fun v => g ((fun a => min (e a) (e' a) * j) + v))
    (e := fun a => (e a - e' a) * j) (e' := fun a => (e' a - e a) * j) (η := η * Λ) (γ := γ * j)
    ⟨fun a => by positivity, by rw [← sum_div, p, div_self P0.ne']⟩ ⟨fun a => by positivity, by rw [← sum_div, q, div_self P0.ne']⟩
    (fun v w i => m (by gcongr)) (fun _ => b _) (fun v => ?_) r (by positivity) (fun a => ?_) fun a => ?_
  · have x : ((fun a => min (e a) (e' a) * j) + fun a => (e a - e' a) * j) = (e · * j) := by ext a; simp only [Pi.add_apply, ← add_mul]; congr; omega
    have y : ((fun a => min (e a) (e' a) * j) + fun a => (e' a - e a) * j) = (e' · * j) := by ext a; simp only [Pi.add_apply, ← add_mul]; congr; omega
    simp only [x, y] at this
    linear_combination (norm := (apply le_of_eq; field)) this + Λ * (small + lt.le)
  · have := h ((fun a => min (e a) (e' a) * j) + v)
    conv at this => enter [2, 2, a]; rw [← posPart_sub_negPart (c a), sub_mul, add_assoc]
    rw [sum_sub_distrib] at this
    simp only [draw, div_mul_eq_mul_div, ← sum_div]
    linear_combination (norm := (apply le_of_eq; field)) this / P
  · refine (le_or_gt (c a) 0).imp (fun h => by simp [h]) fun h => ?_
    have i := (room a).resolve_left fun i => h.not_ge i.1
    have : 0 ≤ r / j * (c a / P) := by positivity
    rw [posPart_of_nonneg h.le, Nat.cast_mul, Nat.cast_sub (Nat.cast_le (α := ℝ).1 (by linarith))]
    linear_combination (norm := (apply le_of_eq; field)) (j : ℝ) * i.le
  · refine (le_or_gt (e' a) (e a)).imp (fun h => by simp [h]) fun h => ?_
    have i := (room a).resolve_left fun i => h.not_ge i.2
    rw [Nat.cast_mul, Nat.cast_sub h.le]
    linear_combination (norm := (apply le_of_eq; field)) (j : ℝ) * i.le + r / P * neg_le_negPart (c a)

end SteinbergRankThree.Hodge.Power
