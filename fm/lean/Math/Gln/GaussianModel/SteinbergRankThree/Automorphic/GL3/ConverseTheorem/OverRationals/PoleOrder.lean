import Mathlib

noncomputable section
namespace AutomorphicGLn.Converse.Rational
open Filter Topology Real

def weight (s : ℝ) (p j : ℕ) : ℝ := (j * (p : ℝ) ^ (j * s))⁻¹

theorem weight_nonneg (s : ℝ) (p j : ℕ) : 0 ≤ weight s p j := by unfold weight; positivity

theorem weight_le {s : ℝ} (hs : 1 ≤ s) (p : Nat.Primes) (j : ℕ+) : weight s p j ≤ weight 1 p j := by
  have : (1 : ℝ) ≤ (p : ℕ) := mod_cast p.2.one_le
  have := j.pos
  unfold weight; gcongr

theorem weight_one_le (p : ℕ) (j : ℕ+) : weight 1 p j ≤ (p : ℝ)⁻¹ ^ (j : ℕ) := by
  rw [weight, mul_one, rpow_natCast, mul_inv, inv_pow]
  exact mul_le_of_le_one_left (by positivity) (Nat.cast_inv_le_one _)

theorem tendsto_log_pole : Tendsto (fun s : ℝ => log (1 / (s - 1))) (𝓝[>] 1) atTop := by
  simp only [one_div]
  refine tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩))
  · exact ((continuous_sub_right (1 : ℝ)).tendsto' 1 0 (by simp)).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun s hs => sub_pos.2 (Set.mem_Ioi.1 hs)

def IsLocal (a : ℕ → ℕ → ℝ) : Prop := ∀ p : Nat.Primes, Summable fun j : ℕ+ => a p j * weight 1 p j

structure Slope (a : ℕ → ℕ → ℝ) (m : ℝ) : Prop where
  isLocal : IsLocal a
  summable (s : ℝ) : 1 < s → Summable fun n : Nat.Primes × ℕ+ => a n.1 n.2 * weight s n.1 n.2
  tendsto : Tendsto (fun s => (∑' n : Nat.Primes × ℕ+, a n.1 n.2 * weight s n.1 n.2) / log (1 / (s - 1))) (𝓝[>] 1) (𝓝 m)

variable {a b : ℕ → ℕ → ℝ} {m m' C : ℝ}

theorem isLocal_of_le (h : ∀ p : ℕ, p.Prime → ∃ C r : ℝ, 0 ≤ r ∧ r < p ∧ ∀ j, |a p j| ≤ C * r ^ j) : IsLocal a := fun p => by
  obtain ⟨C, r, r0, rp, h⟩ := h p p.2
  refine .of_norm_bounded (((summable_geometric_of_lt_one (r := r / (p : ℕ)) (by positivity)
    ((div_lt_one (r0.trans_lt rp)).2 rp)).mul_left C).comp_injective PNat.coe_injective) fun j => ?_
  refine (norm_mul_le_of_le (h j) ((norm_of_nonneg (weight_nonneg ..)).trans_le (weight_one_le p j))).trans_eq ?_
  simp only [Function.comp, div_eq_mul_inv, mul_pow, mul_assoc]

theorem IsLocal.mono (h : IsLocal a) (le : ∀ p j, |b p j| ≤ |a p j|) : IsLocal b := fun p =>
  .of_norm_bounded (h p).norm fun j => by simp only [norm_mul]; gcongr; exact le _ _

namespace Slope

theorem add (h : Slope a m) (h' : Slope b m') : Slope (a + b) (m + m') where
  isLocal p := by simpa only [Pi.add_apply, add_mul] using (h.isLocal p).add (h'.isLocal p)
  summable s hs := by simpa only [Pi.add_apply, add_mul] using (h.summable s hs).add (h'.summable s hs)
  tendsto := (h.tendsto.add h'.tendsto).congr' <| eventually_nhdsWithin_of_forall fun s hs => by
    simp only [Pi.add_apply, add_mul, (h.summable s hs).tsum_add (h'.summable s hs), add_div]

theorem zero : Slope 0 0 := ⟨fun _ => by simp, by simp, by simp⟩

theorem unique (h : Slope a m) (h' : Slope a m') : m = m' := tendsto_nhds_unique h.tendsto h'.tendsto

theorem of_summable (h : Summable fun n : Nat.Primes × ℕ+ => ‖a n.1 n.2 * weight 1 n.1 n.2‖) : Slope a 0 := by
  have le (s : ℝ) (hs : 1 < s) (n : Nat.Primes × ℕ+) : ‖a n.1 n.2 * weight s n.1 n.2‖ ≤ ‖a n.1 n.2 * weight 1 n.1 n.2‖ := by
    simp only [norm_mul, norm_of_nonneg (weight_nonneg ..)]; gcongr; exact weight_le hs.le _ _
  refine ⟨h.of_norm.prod_factor, fun s hs => .of_norm_bounded h (le s hs), ?_⟩
  exact isBoundedUnder_le_mul_tendsto_zero
    (isBoundedUnder_of_eventually_le (eventually_nhdsWithin_of_forall fun s hs => tsum_of_norm_bounded h.hasSum (le s hs)))
    tendsto_log_pole.inv_tendsto_atTop

theorem of_small (ha : IsLocal a) (h : ∀ᶠ p : ℕ in atTop, p.Prime → a p 1 = 0 ∧ ∀ j, |a p j| ≤ C) : Slope a 0 := by
  refine of_summable ((summable_prod_of_nonneg fun _ => norm_nonneg _).2 ⟨fun p => (ha p).norm, ?_⟩)
  obtain ⟨g, hg⟩ : Summable fun j : ℕ+ => 4 * (1 / 2 : ℝ) ^ (j : ℕ) :=
    (summable_geometric_two.mul_left 4).comp_injective PNat.coe_injective
  refine .of_norm_bounded_eventually ((((summable_nat_pow_inv.2 one_lt_two).mul_left C).mul_right g).comp_injective
    Nat.Primes.coe_nat_injective) ?_
  filter_upwards [Nat.Primes.coe_nat_injective.tendsto_cofinite.eventually (Nat.cofinite_eq_atTop ▸ h)] with p hp
  obtain ⟨one, le⟩ := hp p.2
  have C0 : 0 ≤ C := (abs_nonneg _).trans (le 0)
  refine tsum_of_norm_bounded (hg.mul_left _) fun j => ?_
  obtain e | ⟨i, e⟩ : (j : ℕ) = 1 ∨ ∃ i, (j : ℕ) = 2 + i := by
    have := j.pos; exact or_iff_not_imp_left.2 fun _ => ⟨j - 2, by omega⟩
  · simp only [e, one, zero_mul, norm_zero]; positivity
  rw [norm_norm]
  refine (norm_mul_le_of_le (le j) ((norm_of_nonneg (weight_nonneg ..)).trans_le (weight_one_le p j))).trans ?_
  have : ((p : ℕ) : ℝ)⁻¹ ^ i ≤ (1 / 2) ^ i := by rw [one_div]; gcongr; exact mod_cast p.2.two_le
  rw [e, pow_add]; grw [this]; exact le_of_eq (by ring)

theorem congr (h : Slope a m) (hb : IsLocal b)
    (e : ∀ᶠ p : ℕ in atTop, p.Prime → b p 1 = a p 1 ∧ ∀ j, |b p j - a p j| ≤ C) : Slope b m := by
  simpa using h.add (of_small (a := b - a) (C := C)
    (fun p => by simpa only [Pi.sub_apply, sub_mul] using (hb p).sub (h.isLocal p))
    (by simpa only [Pi.sub_apply, sub_eq_zero] using e))

theorem primes (h : Slope a m) (le : ∀ᶠ p : ℕ in atTop, p.Prime → ∀ j, |a p j| ≤ C) :
    Tendsto (fun s : ℝ => (∑' p : Nat.Primes, a p 1 * (p : ℝ) ^ (-s)) / log (1 / (s - 1))) (𝓝[>] 1) (𝓝 m) := by
  have h' : Slope (fun p j => if j = 1 then a p j else 0) m :=
    h.congr (C := C) (h.isLocal.mono fun p j => by split_ifs <;> simp) <| le.mono fun p le hp =>
      ⟨by simp, fun j => le_trans (by split_ifs <;> simp) (le hp j)⟩
  refine h'.tendsto.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
  refine congrArg (· / _) ((h'.summable s hs).tsum_prod.trans (tsum_congr fun p => ?_))
  rw [tsum_eq_single 1 fun j hj => by simp [hj]]
  simp [weight, rpow_neg]

end Slope
end AutomorphicGLn.Converse.Rational
