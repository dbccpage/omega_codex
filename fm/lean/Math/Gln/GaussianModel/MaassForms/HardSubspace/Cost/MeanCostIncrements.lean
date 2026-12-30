import Mathlib

noncomputable section
namespace Maass.HardSubspace₂.MatrixWeightRulesCost
open Filter Topology
variable {M P : Type*} [AddCommMonoid M] [Fintype P] {c : M → ℝ} {a b m u : M} {t : ℝ}

def Rule (c : M → ℝ) (a b : M) : Prop := ∀ z, c (a + z) ≤ c (b + z)

theorem Rule.le (h : Rule c a b) : c a ≤ c b := by simpa using h 0

theorem Rule.nsmul (h : Rule c a b) : ∀ n : ℕ, Rule c (n • a) (n • b)
  | 0, z => by simp
  | n + 1, z => by
    rw [succ_nsmul, succ_nsmul', add_assoc, add_assoc]
    exact (h.nsmul n _).trans (add_left_comm (n • b) a z ▸ h _)

structure Gauge (c : M → ℝ) : Prop where
  add (a b : M) : c (a + b) ≤ c a + c b
  mono (a : M) : Rule c 0 a

structure Sublinear (c : M → ℝ) : Prop extends Gauge c where
  smul (n : ℕ) (a : M) : c (n • a) = n * c a

def mean (c : M → ℝ) (a : M) : ℝ := limUnder atTop fun n : ℕ => c (n • a) / n

def marginal (c : M → ℝ) (m a : M) : ℝ := ⨅ n : ℕ, c (a + n • m) - n * c m

namespace Gauge
variable (h : Gauge c)
include h

theorem nonneg (a) : 0 ≤ c a := by have := h.add a a; have := h.mono a a; rw [zero_add] at this; linarith

theorem tendsto (a) : Tendsto (fun n : ℕ => c (n • a) / n) atTop (𝓝 (mean c a)) :=
  tendsto_nhds_limUnder ⟨_, Subadditive.tendsto_lim (u := fun n => c (n • a)) (fun _ _ => by simpa [add_nsmul] using h.add ..)
    ⟨0, Set.forall_mem_range.2 fun _ => div_nonneg (h.nonneg _) (by simp)⟩⟩

theorem mean_le_mean {d : M → ℝ} (k : Gauge d) (l : ∀ n : ℕ, c (n • a) ≤ d (n • b)) : mean c a ≤ mean d b :=
  le_of_tendsto_of_tendsto' (h.tendsto a) (k.tendsto b) fun n => by grw [l]

theorem rule (r : Rule c a b) : Rule (mean c) a b := fun _ => h.mean_le_mean h fun n => by simpa [nsmul_add] using r.nsmul n _

theorem mean_le (a) : mean c a ≤ c a := le_of_tendsto (h.tendsto a) <| (eventually_ge_atTop 1).mono fun n l => by
  rw [div_le_iff₀ (by positivity)]
  induction n, l using Nat.le_induction with
  | base => simp
  | succ n _ k => grw [succ_nsmul, h.add, k]; simp [mul_add]

protected theorem mean : Sublinear (mean c) where
  add a b := le_of_tendsto_of_tendsto' (h.tendsto _) ((h.tendsto a).add (h.tendsto b)) fun n => by grw [nsmul_add, h.add, add_div]
  mono a := h.rule (h.mono a)
  smul k a := by
    refine tendsto_nhds_unique (h.tendsto _) ?_
    rcases k.eq_zero_or_pos with rfl | p
    · simpa using tendsto_const_div_atTop_nhds_zero_nat (c 0)
    refine (((h.tendsto a).comp (tendsto_id.atTop_mul_const' p)).const_mul (k : ℝ)).congr fun n => ?_
    simp [mul_smul]; field_simp

end Gauge

namespace Sublinear
variable (h : Sublinear c)
include h

theorem zero : c 0 = 0 := by simpa using h.smul 0 0

theorem tendsto (m a) : Tendsto (fun n : ℕ => c (a + n • m) - n * c m) atTop (𝓝 (marginal c m a)) :=
  tendsto_atTop_ciInf (antitone_nat_of_succ_le fun n => by rw [succ_nsmul, ← add_assoc]; push_cast; linarith [h.add (a + n • m) m])
    ⟨0, Set.forall_mem_range.2 fun n => by simpa [h.smul] using h.mono a (n • m)⟩

theorem rule (r : Rule c a b) : Rule (marginal c m) a b := fun _ =>
  le_of_tendsto_of_tendsto' (h.tendsto ..) (h.tendsto ..) fun n => by simpa [add_assoc] using r _

theorem marginal_le (m a) : marginal c m a ≤ c a := le_of_tendsto' (h.tendsto ..) fun n => by simpa [h.smul] using h.add a (n • m)

protected theorem marginal (m) : Sublinear (marginal c m) where
  add a b := le_of_tendsto_of_tendsto' ((h.tendsto ..).comp (tendsto_id.atTop_add_atTop tendsto_id)) ((h.tendsto m a).add (h.tendsto m b)) fun n => by
    have := h.add (a + n • m) (b + n • m)
    rw [add_add_add_comm] at this; simp [add_nsmul]; linarith
  mono a := h.rule (h.mono a)
  smul k a := by
    rcases k.eq_zero_or_pos with rfl | p
    · simp [marginal, h.smul]
    refine tendsto_nhds_unique ((h.tendsto ..).comp (tendsto_id.const_mul_atTop' p)) (((h.tendsto m a).const_mul (k : ℝ)).congr fun n => ?_)
    simp only [Function.comp_apply, id, mul_smul, ← nsmul_add, h.smul]; push_cast; ring

theorem marginal_self (m a) : marginal c m (m + a) = c m + marginal c m a :=
  tendsto_nhds_unique (h.tendsto ..) <| (((h.tendsto m a).comp (tendsto_add_atTop_nat 1)).const_add (c m)).congr fun n => by
    rw [Function.comp_apply, succ_nsmul, ← add_assoc, add_rotate m]; push_cast; ring

theorem marginal_of (k : ∀ z, c (a + z) = t + c z) : marginal c m a = t := by simp [marginal, k, h.smul]

end Sublinear

structure Linked (S : P → AddSubmonoid (M × M)) (c : M → ℝ) (d : P → M → ℝ) : Prop where
  product (a : M) : Fintype.card P * c a ≤ ∑ p, d p a
  compare (p) : ∀ x ∈ S p, d p x.1 ≤ c x.2

def final (c : M → ℝ) (m u a : M) : ℝ := marginal (marginal (mean c) m) u a / marginal (mean c) m u

namespace Linked
variable {S : P → AddSubmonoid (M × M)} {d : P → M → ℝ} (L : Linked S c d)
include L

theorem eq (s : ∀ p, (m, m) ∈ S p) (p) : d p m = c m :=
  (Finset.sum_eq_sum_iff_of_le fun p _ => L.compare p _ (s p)).1
    ((Finset.sum_le_sum fun p _ => L.compare p _ (s p)).antisymm (by simpa using L.product m)) p (Finset.mem_univ _)

protected theorem mean (h : Gauge c) (k : ∀ p, Gauge (d p)) : Linked S (mean c) fun p => mean (d p) where
  product a := le_of_tendsto_of_tendsto' ((h.tendsto a).const_mul _) (tendsto_finsetSum _ fun p _ => (k p).tendsto a) fun n => by
    grw [← mul_div_assoc, L.product, Finset.sum_div]
  compare p _ s := (k p).mean_le_mean h fun n => L.compare p _ (nsmul_mem s n)

protected theorem marginal (h : Sublinear c) (k : ∀ p, Sublinear (d p)) (s : ∀ p, (m, m) ∈ S p) : Linked S (marginal c m) fun p => marginal (d p) m where
  product a := le_of_tendsto_of_tendsto' ((h.tendsto m a).const_mul _) (tendsto_finsetSum _ fun p _ => (k p).tendsto m a) fun n => by
    simpa [L.eq s, mul_sub] using L.product _
  compare p _ r := le_of_tendsto_of_tendsto' ((k p).tendsto ..) (h.tendsto ..) fun n => by
    simpa [L.eq s] using L.compare p _ (add_mem r (nsmul_mem (s p) n))

protected theorem final (h : Gauge c) (k : ∀ p, Gauge (d p)) (s : ∀ p, (m, m) ∈ S p) (r : ∀ p, (u, u) ∈ S p) :
    Linked S (final c m u) fun p => final (d p) m u := by
  have L := (L.mean h k).marginal h.mean (fun p => (k p).mean) s
  have L' := L.marginal (h.mean.marginal m) (fun p => (k p).mean.marginal m) r
  have := (h.mean.marginal m).nonneg u
  refine ⟨fun a => ?_, fun p x s => ?_⟩ <;> simp only [final, L.eq r]
  · grw [← mul_div_assoc, L'.product, Finset.sum_div]
  · grw [L'.compare p x s]

end Linked

namespace Gauge
variable (h : Gauge c)
include h

theorem final_le (r : Rule (mean c) a b) : final c m u a ≤ final c m u b :=
  div_le_div_of_nonneg_right ((h.mean.marginal m).rule (h.mean.rule r)).le ((h.mean.marginal m).nonneg u)

protected theorem final (m u) : Sublinear (final c m u) where
  add a b := (div_le_div_of_nonneg_right (((h.mean.marginal m).marginal u).add a b) ((h.mean.marginal m).nonneg u)).trans_eq (add_div ..)
  mono a z := h.final_le fun y => by simpa [add_assoc] using h.mean.mono a (z + y)
  smul n a := by simp [final, ((h.mean.marginal m).marginal u).smul, mul_div_assoc]

theorem final_one : final c m u u ≤ 1 := div_le_one_of_le₀ ((h.mean.marginal m).marginal_le ..) ((h.mean.marginal m).nonneg u)

theorem final_unit (p : 0 < final c m u a) : final c m u (u + b) = 1 + final c m u b := by
  rw [final, (h.mean.marginal m).marginal_self, add_div, div_self (div_ne_zero_iff.1 p.ne').2, final]

theorem le_final {n : ℕ} (r : Rule c m (n • u)) (l : c u ≤ 1) : mean c m ≤ final c m u m := by
  have k := h.mean.marginal m
  have a := (h.mean.rule (m := m) (h.rule r)).le
  have e := h.mean.marginal_self m 0
  rw [add_zero, k.zero, add_zero] at e
  rw [final, k.marginal_of (h.mean.marginal_self m)]
  rcases (k.nonneg u).eq_or_lt with z | p
  · simpa [← z, k.smul, e] using a
  · exact le_div_self (h.mean.nonneg m) p (((h.mean.marginal_le ..).trans (h.mean_le u)).trans l)

end Gauge
end Maass.HardSubspace₂.MatrixWeightRulesCost
