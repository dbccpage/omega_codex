import Gln.GaussianModel.Foundations.Motives.Readings.Values.ValueCharge
import Gln.GaussianModel.Foundations.Motives.Readings.Values.CharacteristicFunctions

noncomputable section
namespace GaussianFoundations.Motives.Readings.Values
open Set Function _root_.GaussianFoundations.Flag Filter Topology MeasureTheory ProbabilityTheory
variable {L : Lin} [World L] {s s' : Site} {e f e' f' : ℕ → Site} {k : ℕ} {α κ : ℝ}

def Apart (s : Site) (e f : ℕ → Site) : Prop := ∀ i j, (e i = e j ↔ i = j) ∧ (f i = f j ↔ i = j) ∧ e i ≠ f j ∧ e i ≠ s ∧ f i ≠ s

namespace Bits
variable (B : Bits L)

def tree (s : Site) : ℕ → (ℕ → Site) → L.SubspaceFlag
  | 0, e => B.added (e 0) s
  | k + 1, e => mid (tree s k fun i => e (2 * i)) (tree s k fun i => e (2 * i + 1))

theorem tree_induction (p : L.SubspaceFlag → Prop) (m : ∀ y z, p y → p z → p (mid y z)) (h : ∀ i < 2 ^ k, p (B.added (e i) s)) : p (B.tree s k e) := by
  induction k generalizing e with
  | zero => exact h 0 one_pos
  | succ k ih => exact m _ _ (ih fun i l => h _ (by lia)) (ih fun i l => h _ (by lia))

theorem copy_tree (g) : copy g (B.tree s k e) = B.tree (g s) k fun i => g (e i) := by
  induction k generalizing e with
  | zero => exact B.copy_added g
  | succ k ih => simp only [tree, (isEmb_copy g).map_mid, ih]

theorem d2_tree_eq (h : Apart s e f) (h' : Apart s' e' f') : d2 (B.tree s k e) (B.tree s k f) = d2 (B.tree s' k e') (B.tree s' k f') := by
  obtain ⟨g, q⟩ := Site.exists_perm (u := Option.elim' s (Sum.elim e f)) (v := Option.elim' s' (Sum.elim e' f')) <| by
    rintro (_ | i | i) (_ | j | j) <;> simp only [Option.elim', Sum.elim_inl, Sum.elim_inr]
    exacts [by grind [h j j, h' j j], by grind [h j j, h' j j], by simp [h i i, h' i i], by simp [h i j, h' i j], by simp [h i j, h' i j],
      by simp [h i i, h' i i], by grind [h j i, h' j i], by simp [h i j, h' i j]]
  simp [Option.forall] at q
  simp only [← (isEmb_copy g).d2 (B.tree s k e), copy_tree, q]

variable {B} (cost : ∀ i s, i ≠ s → d2 (B.added i s) (B.bit s) = α)

include cost in
theorem d2_added {i j} (n : i ≠ j) (hi : i ≠ s) (hj : j ≠ s) : d2 (B.added i s) (B.added j s) = α := by
  have fix : B.gate (addBit j i) • B.bit s = B.bit s := B.gate_smul_eq_self_of_disjoint (addBit_on j i) B.centred_bit (by simp [hi.symm, hj.symm])
  have : addBit j s * addBit j i * addBit i s = addBit i s * addBit j i := gate_ext fun x t => by
    by_cases e : t = s <;> simp [addBit_apply, e, n.symm, hi, hj, hi.symm]
  rw [← cost i s hi, ← d2_aut (B.gate (addBit j s * addBit j i)) _ (B.bit s)]; unfold added
  rw [← mul_smul, ← map_mul, this]; simp only [map_mul, mul_smul, fix]

include cost in
theorem d2_tree (h : Apart s e f) : d2 (B.tree s k e) (B.tree s k f) ^ 2 ≤ α ^ 2 / 2 ^ k := by
  induction k generalizing e f with
  | zero => obtain ⟨-, -, n, a, b⟩ := h 0 0; simp [tree, d2_added cost n a b]
  | succ k ih =>
    have halve {a a' b b' : L.SubspaceFlag} {D} (h₁ : d2 a b = D) (h₂ : d2 a b' = D) (h₃ : d2 a' b = D) (h₄ : d2 a' b' = D) (h₅ : d2 a a' = D) (h₆ : d2 b b' = D) :
        d2 (mid a a') (mid b b') ^ 2 ≤ D ^ 2 / 2 := by
      grw [d2_mid_sq_le, d2_comm _ b, d2_comm _ b', d2_mid_sq_le, d2_mid_sq_le]
      simp only [d2_comm b a, d2_comm b a', d2_comm b', *]; linarith
    refine (halve (D := d2 (B.tree s k e) (B.tree s k f)) ?_ ?_ ?_ ?_ ?_ ?_).trans (by grw [ih h, div_div, pow_succ 2]) <;>
      refine B.d2_tree_eq (fun i j => ?_) h <;> simp [fun i j => (h i j).1, fun i j => (h i j).2.1, fun i j => (h i j).2.2.1, fun i => (h i i).2.2.2] <;> lia

include cost in
theorem norm_tree (h : Injective e) (n : ∀ i, e i ≠ s) : ‖B.tree s (k + 1) e‖ ≤ 1 - α ^ 2 / 8 := by
  induction k generalizing e with
  | zero =>
    have u := d2_sq (B.added (e 0) s) (B.added (e 1) s)
    have v := norm_mid_sq (B.added (e 0) s) (B.added (e 1) s)
    have w i : ‖B.added i s‖ = 1 := by simp [added]
    simp only [d2_added cost (h.ne zero_ne_one) (n 0) (n 1), w] at u v
    show ‖mid (B.added (e 0) s) (B.added (e 1) s)‖ ≤ _; linarith [sq_nonneg (‖mid (B.added (e 0) s) (B.added (e 1) s)‖ - 1)]
  | succ k ih => grw [tree, norm_mid_le, ih (by simp [Injective, h.eq_iff]) fun _ => n _, ih (by simp [Injective, h.eq_iff]) fun _ => n _]; simp

include cost in
theorem pair_tree (h : Injective e) (n : ∀ i, e i ≠ s) {T : Finset Site} (m : ∀ i < 2 ^ (k + 1), e i ∈ T) (o : s ∉ T) :
    α ^ 2 / 8 ≤ pair (B.tree s (k + 1) e) (B.total T) := by
  let ξ := ones T + .single s 1
  have all : 1 ≤ pair (B.tree s (k + 1) e) (B.q ξ) := B.tree_induction (1 ≤ pair · (B.q ξ)) (fun y z _ _ => by linarith [le_pair_mid (B.q ξ) y z]) fun i l => by
    rw [← B.gate_q (addBit_on (e i) s) (by simp [ξ, ones_eq, m i l, o, n i]), added, pair_aut, pair_bit]; simp [ξ, ones_eq, o]
  have one := (abs_le.1 (abs_pair_le (B.tree s (k + 1) e) (B.neg.bit s))).1
  rw [norm_bit] at one
  grw [show B.total T = B.q ξ + B.neg.bit s from .trans (congrArg B.q (by simp [ξ])) (B.q_add ..), ← le_pair_add_right]
  linarith [norm_tree (k := k) cost h n]

include cost in
theorem le_var (k : ℕ) : α ^ 2 / 8 ≤ √(α ^ 2 / 2 ^ (k + 1)) * √(B.var (2 ^ (k + 1))) := by
  let E := Infinite.natEmbedding Site
  have inj : Injective fun i => E (2 * i) := by simp [Injective]
  let T := (Finset.range (2 ^ (k + 1))).map ⟨_, inj⟩
  have mem i (l : i < 2 ^ (k + 1)) : E (2 * i) ∈ T := by simpa [T]
  let y s := B.tree s (k + 1) fun i => E (2 * i)
  have lower {z} (m : B.MidpointHull T z) : ∀ᶠ s in cofinite, (∀ i, E i ≠ s) → α ^ 2 / 8 ≤ pair z (y s) := by
    induction m with
    | @gate γ keep =>
      obtain ⟨U, g⟩ := Gate.exists_finset γ
      filter_upwards [U.eventually_cofinite_notMem] with s o n
      have : B.gate γ • y s = y s := B.tree_induction (fun y => B.gate γ • y = y) (by simp +contextual [aut_mid]) fun i l => by
        have : γ * addBit (E (2 * i)) s = addBit (E (2 * i)) s * γ := gate_ext fun x t => by
          have := keep x (mem i l)
          have := @g.reads ((addBit (E (2 * i)) s).1 x) x (fun t m => by simp [addBit_apply]; grind) t
          by_cases m : t ∈ U <;> simp_all [addBit_apply, g.writes]; grind
        rw [added, ← mul_smul, ← map_mul, this, map_mul, mul_smul, B.gate_smul_eq_self_of_disjoint g B.centred_bit (by simpa)]
      rw [← this, pair_aut, Flag.pair_comm]; exact pair_tree cost inj (fun _ => n _) mem (by simp [T, n])
    | mid _ _ h k => filter_upwards [h, k] with s h k n; grw [← le_pair_mid]; linarith [h n, k n]
  obtain ⟨z, m, t⟩ := B.exists_converges T
  rw [show √(B.var (2 ^ (k + 1))) = ‖B.value T‖ by rw [← Real.sqrt_sq (Flag.norm_nonneg _), norm_value]; simp [T]]
  rw [← zero_add (_ * ‖B.value T‖)]; refine ge_of_tendsto' (t.add_const _) fun j => ?_
  obtain ⟨u, -, o⟩ := Site.exists_new Unit ((countable_range E).union (lower (m j)).countable)
  replace o := o (); generalize u () = s at o
  have n i : E i ≠ s := fun e => o (.inl ⟨i, e⟩)
  have l : α ^ 2 / 8 ≤ pair (z j) (y s) := by_contra fun h => o (.inr fun k => h (k n))
  let y' := B.tree s (k + 1) fun i => E (2 * i + 1)
  have c : Centred (↑T)ᶜ y' := B.tree_induction _ (fun _ _ h k => (Centred.add h k).smul _) fun i _ =>
    (B.centred_gate_smul (addBit_on _ s) (B.centred_bit.mono (by simp))).mono (by simp [insert_subset_iff, T, n]; lia)
  have a := (abs_le.1 (abs_pair_sub_le (z j) (B.value T) (y s))).2
  have b := (abs_le.1 (abs_pair_sub_le (y s) y' (B.value T))).2
  grw [c.pair (B.centred_value T) disjoint_compl_left, Real.le_sqrt_of_sq_le (d2_tree cost fun i j => by simp [n]; lia)] at b
  · grw [(norm_tree cost inj fun _ => n _).trans (sub_le_self 1 (by positivity))] at a
    exacts [by linarith [Flag.pair_comm (y s) (B.value T)], d2_nonneg ..]
  · simp

variable (B) in
include B in
theorem exists_rate : ∃ B : Bits L, ∃ κ ∈ Ioc 0 1, Tendsto (fun n => B.var n / n) atTop (𝓝 κ) := by
  obtain ⟨B, α, l, cost⟩ := B.exists_sign
  have pos : 0 < α := lt_of_lt_of_le (by positivity) l
  have sub : Subadditive (-B.var ·) := fun a b => by
    obtain ⟨T, e⟩ := Infinite.exists_subset_card_eq Site (a + b)
    obtain ⟨S, l, rfl⟩ := T.exists_subset_card_eq (n := a) (by lia)
    have := (sq_nonneg _).trans (B.d2_add_value (Finset.disjoint_sdiff (s := S) (t := T)))
    simp [Finset.card_sdiff_of_subset l, e] at this ⊢; linarith
  have le n : B.var n / n ≤ 1 := div_le_one_of_le₀ (B.var_le n) n.cast_nonneg
  have t := (sub.tendsto_lim ⟨-1, forall_mem_range.2 fun n => by simp [neg_div, le]⟩).neg
  simp only [neg_div, neg_neg] at t
  refine ⟨B, _, ⟨?_, le_of_tendsto' t le⟩, t⟩
  have : α ^ 2 / 8 ≤ _ := ge_of_tendsto' ((t.comp ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1))).const_mul (α ^ 2)).sqrt
    fun k => (le_var cost k).trans_eq (by rw [← Real.sqrt_mul (by positivity)]; congr 1; simp; ring)
  exact pos_of_mul_pos_right (Real.sqrt_pos.1 (this.trans_lt' (by positivity))) (sq_nonneg α)

theorem exists_blocks (U : Finset Site) (m : ℕ) (T : Finset Site) (l : m * U.card ≤ T.card) : ∃ z : L.SubspaceFlag, Centred T z ∧ ‖z‖ ^ 2 = m * B.var U.card ∧
    (∀ t, charFun z.law t = charFun (B.value U).law t ^ m) ∧ ∀ T' ⊇ T, m * B.var U.card ≤ pair (B.value T') z := by
  induction m generalizing T with
  | zero => exact ⟨0, .zero, by simp, fun t => by simpa using charFun_smul (0 : L.SubspaceFlag) le_rfl t, by simp⟩
  | succ m ih =>
    obtain ⟨S, s, e⟩ := T.exists_subset_card_eq (n := U.card) (by nlinarith)
    obtain ⟨z, c, n, f, p⟩ := ih (T \ S) (by rw [Finset.card_sdiff_of_subset s]; lia)
    have d : Disjoint ((T \ S : Finset Site) : Set Site) S := by simp [disjoint_sdiff_left]
    have k := B.centred_value S
    refine ⟨z + B.value S, (c.mono (by simp)).add (k.mono s), ?_, fun t => ?_, fun T' h => ?_⟩
    · simp [Flag.norm_add_sq, n, c.pair k d, norm_value, e, add_mul]
    · rw [charFun_add c.lies k.lies d, f, B.law_value e, pow_succ]
    · grw [← le_pair_add_right, ← p T' (Finset.sdiff_subset.trans h), ← B.norm_le_pair (s.trans h)]; simp [norm_value, e, add_mul]

theorem gaussian (pos : 0 < κ) (rate : Tendsto (fun n => B.var n / n) atTop (𝓝 κ)) {T : ℕ → Finset Site} (big : Tendsto (T · |>.card) atTop atTop)
    {f : ℝ → ℝ} (C : ℝ) : Continuous f → (∀ x, |f x| ≤ C * (x ^ 2 + 1)) →
    Tendsto (fun n => ∫ x, f x ∂((√(κ * (T n).card))⁻¹ • B.value (T n)).law) atTop (𝓝 (∫ x, f x ∂gaussianReal 0 1)) := by
  have nn (x : ℝ) : 0 ≤ (√x)⁻¹ := by positivity
  replace rate := rate.div_const κ; rw [div_self pos.ne'] at rate
  have v : Tendsto (fun n => ‖(√(κ * (T n).card))⁻¹ • B.value (T n)‖ ^ 2) atTop (𝓝 1) := (rate.comp big).congr fun n => by
    rw [Flag.norm_smul _ (nn _), mul_pow, norm_value, inv_pow, Real.sq_sqrt (by positivity)]; simp; ring
  refine tendsto_gaussian (fun t => Metric.tendsto_nhds.2 fun ε p => ?_) v C
  obtain ⟨b, l, h⟩ := ((((rate.sqrt.const_mul 2).const_sub 1).add_const 1).sqrt.const_mul |t| |>.eventually_lt_const (u := ε) (by norm_num [p])
    |>.and (rate.eventually_const_lt one_pos)).exists
  obtain ⟨U, rfl⟩ := Infinite.exists_subset_card_eq Site b
  have b : 0 < U.card := Nat.pos_of_ne_zero fun e => by simp [e] at h
  replace h : 0 < B.var U.card := by rwa [div_pos_iff_of_pos_right pos, div_pos_iff_of_pos_right (by positivity)] at h
  have := isProbability (B.value U)
  have many := (Nat.tendsto_div_const_atTop b.ne').comp big
  have clt := (tendsto_charFun_inv_sqrt_mul_pow (P := (B.value U).law) (X := ((√(B.var U.card))⁻¹ * ·)) (by fun_prop)
    ((integral_const_mul _ id).trans (mul_eq_zero_of_right _ (B.centred_value U).mean))
    (by simp [mul_pow, integral_const_mul, ← Flag.norm_sq, norm_value, h.le, h.ne']) t).comp many
  have share := (tendsto_nat_floor_mul_div_atTop (a := (U.card : ℝ)⁻¹) (by positivity)).comp (tendsto_natCast_atTop_atTop.comp big)
  have lim := (((v.sub (((share.const_mul (B.var U.card)).div_const κ).sqrt.const_mul 2)).add_const 1).sqrt.const_mul |t|).add
    (tendsto_iff_dist_tendsto_zero.1 clt)
  filter_upwards [lim.eventually_lt_const ((add_zero _).trans_lt l), many.eventually_gt_atTop 0] with n l m
  simp only [Function.comp_apply, inv_mul_eq_div (U.card : ℝ), Nat.floor_div_eq_div, charFun_map_mul] at l m
  obtain ⟨z, -, s, c, q⟩ := B.exists_blocks U _ (T n) (Nat.div_mul_le_self ..)
  generalize (T n).card / U.card = k at *
  refine (dist_triangle _ (charFun ((√(k * B.var U.card))⁻¹ • z).law t) _).trans_lt (l.trans_le' (add_le_add ?_ (le_of_eq ?_)))
  · grw [dist_charFun, d2_eq]; gcongr
    · grw [pair_smul_left _ _ (nn _), pair_smul_right _ _ (nn _), ← q _ subset_rfl, inv_mul_eq_div, inv_mul_eq_div, Real.div_sqrt, ← Real.sqrt_div (by positivity)]
      exact le_of_eq (by congr 1; ring)
    · rw [Flag.norm_smul _ (nn _), mul_pow, s, inv_pow, Real.sq_sqrt (by positivity)]; exact inv_mul_le_one
  · rw [charFun_smul _ (nn _), c]; simp [mul_assoc]

end Bits
end GaussianFoundations.Motives.Readings.Values
