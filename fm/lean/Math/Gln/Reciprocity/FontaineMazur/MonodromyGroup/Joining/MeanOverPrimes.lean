import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice
import Gln.Reciprocity.FontaineMazur.Primes.Main

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Joining

structure Spot where
  p : ℕ
  prime : p.Prime
  u : ℝ

def Spot.high (i : Spot) : ℝ := i.u + log i.p

def late : Filter Spot := comap (fun i => min (log i.p) i.u) atTop

theorem tendsto_low : Tendsto Spot.u late atTop := tendsto_atTop_mono (fun _ => min_le_right ..) tendsto_comap

theorem tendsto_log : Tendsto (fun i : Spot => log i.p) late atTop :=
  tendsto_atTop_mono (fun _ => min_le_left ..) tendsto_comap

theorem tendsto_high : Tendsto Spot.high late atTop := tendsto_low.atTop_add_atTop tendsto_log

theorem tendsto_prime : Tendsto (fun i : Spot => (i.p : ℝ)) late atTop :=
  tendsto_atTop_mono (fun _ => log_le_self (Nat.cast_nonneg _)) tendsto_log

theorem exists_ranges : ∃ 𝒰 : Ultrafilter (ℝ × ℝ × ℝ), ∀ q : ℝ × ℝ × ℝ → Prop,
    (∀ᶠ L in atTop, ∀ᶠ a in atTop, ∀ᶠ x in atTop, q (L, a, x)) → ∀ᶠ k in 𝒰, q k := by
  let F : Filter (ℝ × ℝ × ℝ) := atTop.curry (atTop.curry atTop)
  have : F.NeBot := ⟨fun h => by
    have none : ∀ᶠ _ : ℝ in atTop, ∀ᶠ _ : ℝ in atTop, ∀ᶠ _ : ℝ in atTop, False := (eventually_false_iff_eq_bot (f := F)).2 h
    simp only [eventually_const] at none⟩
  exact ⟨.of F, fun _ h => Ultrafilter.of_le F h⟩

def ranges : Ultrafilter (ℝ × ℝ × ℝ) := exists_ranges.choose

theorem eventually_ranges {q : ℝ × ℝ × ℝ → Prop} (h : ∀ᶠ L in atTop, ∀ᶠ a in atTop, ∀ᶠ x in atTop, q (L, a, x)) :
    ∀ᶠ k in ranges, q k := exists_ranges.choose_spec q h

def average (f : Spot → ℝ) (k : ℝ × ℝ × ℝ) : ℝ :=
  primeMean k.2.2 k.2.1 k.1 fun p u => if h : p.Prime then f ⟨p, h, u⟩ else 0

variable {f g : Spot → ℝ} {m n c L a x : ℝ}

theorem average_eq (g : ℕ → ℝ → ℝ) (h : ∀ i : Spot, i.high = x → f i = g i.p i.u) :
    average f (L, a, x) = primeMean x a L g := by
  refine congrArg (· / L) (Finset.sum_congr rfl fun p hp => ?_)
  have prime := (Primes.mem_between_exp.1 hp).1
  dsimp only
  rw [dif_pos prime, h _ (sub_add_cancel ..)]

theorem average_add (f g : Spot → ℝ) (k) : average (fun i => f i + g i) k = average f k + average g k := by
  simp only [average, primeMean, ← add_div, ← Finset.sum_add_distrib, ← mul_add, dite_add_dite, add_zero]

theorem average_mul (c : ℝ) (f : Spot → ℝ) (k) : average (fun i => c * f i) k = c * average f k := by
  simp only [average, primeMean, ← mul_div_assoc, Finset.mul_sum]
  refine congrArg (· / k.1) (Finset.sum_congr rfl fun p _ => ?_)
  split_ifs <;> ring

theorem average_le (h : ∀ᶠ i in late, f i ≤ g i) : ∀ᶠ k in ranges, average f k ≤ average g k := by
  obtain ⟨N, h⟩ := eventually_atTop.1 (eventually_comap.1 h)
  refine eventually_ranges ?_
  filter_upwards [eventually_ge_atTop 0] with L hL
  filter_upwards [eventually_ge_atTop N] with a ha
  filter_upwards [eventually_ge_atTop (N + a + L)] with x hx
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp => ?_) hL
  obtain ⟨prime, ge, le⟩ := Primes.mem_between_exp.1 hp
  dsimp only at ge le ⊢
  rw [dif_pos prime, dif_pos prime]
  exact mul_le_mul_of_nonneg_left (h (min (log p) (x - log p)) (le_min (by linarith) (by linarith)) _ rfl)
    (Primes.weight_nonneg p)

def HasMean (f : Spot → ℝ) (m : ℝ) : Prop := Tendsto (average f) ranges (𝓝 m)

def mean (f : Spot → ℝ) : ℝ := limUnder ranges (average f)

theorem hasMean_one : HasMean (fun _ => 1) 1 := by
  refine tendsto_iff_forall_eventually_mem.2 fun U hU => eventually_ranges ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  refine .of_forall fun a => Tendsto.eventually_mem ?_ hU
  have lim := Primes.hasDensity_one.tendsto_sum (l := atTop) (X := fun x => exp (x - (a + L))) (Y := fun x => exp (x - a))
    (c := exp L) (tendsto_exp_atTop.comp (IsRange.tendsto_add atTop _))
    (tendsto_const_nhds.congr fun x => by rw [← exp_sub]; congr 1; ring) (one_le_exp hL.le)
  replace lim := lim.div_const L
  rw [log_exp, one_mul, div_self hL.ne'] at lim
  exact lim.congr fun x => (average_eq (fun _ _ => 1) fun _ _ => rfl).symm

namespace HasMean

theorem mean_eq (h : HasMean f m) : mean f = m := Tendsto.limUnder_eq h

protected theorem add (hf : HasMean f m) (hg : HasMean g n) : HasMean (fun i => f i + g i) (m + n) :=
  (Tendsto.add hf hg).congr fun _ => (average_add ..).symm

protected theorem const_mul (hf : HasMean f m) (c : ℝ) : HasMean (fun i => c * f i) (c * m) :=
  (Tendsto.const_mul c hf).congr fun _ => (average_mul ..).symm

protected theorem const (c : ℝ) : HasMean (fun _ => c) c := by simpa only [mul_one] using hasMean_one.const_mul c

protected theorem le (hf : HasMean f m) (hg : HasMean g n) (h : ∀ᶠ i in late, f i ≤ g i) : m ≤ n :=
  le_of_tendsto_of_tendsto hf hg (average_le h)

theorem eventually_lt (h : ∀ᶠ i in late, f i ≤ m) (lt : m < n) : ∀ᶠ k in ranges, average f k < n := by
  filter_upwards [average_le h, Tendsto.eventually_lt_const lt (HasMean.const m)] with _ a b using a.trans_lt b

theorem eventually_gt (h : ∀ᶠ i in late, m ≤ f i) (lt : n < m) : ∀ᶠ k in ranges, n < average f k := by
  filter_upwards [average_le h, Tendsto.eventually_const_lt lt (HasMean.const m)] with _ a b using b.trans_le a

theorem of_tendsto (h : Tendsto f late (𝓝 m)) : HasMean f m :=
  tendsto_order.2 ⟨fun _ lt => (exists_between lt).elim fun _ k => eventually_gt (h.eventually_const_le k.2) k.1,
    fun _ lt => (exists_between lt).elim fun _ k => eventually_lt (h.eventually_le_const k.1) k.2⟩

theorem of_bounded (ge : ∀ i, 0 ≤ f i) (le : ∀ i, f i ≤ 1) : HasMean f (mean f) := by
  obtain ⟨m, -, h⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).ultrafilter_le_nhds' (ranges.map (average f))
    (((eventually_gt (.of_forall ge) neg_one_lt_zero).and (eventually_lt (.of_forall le) one_lt_two)).mono
      fun _ h => ⟨h.1.le, h.2.le⟩)
  exact tendsto_nhds_limUnder ⟨m, h⟩

theorem share_le {Q : Set ℕ} {s : ℝ} (h : HasMean f m) (share : HasShare Q s) (hc : 0 ≤ c) (nonneg : ∀ i, 0 ≤ f i)
    (le : ∀ᶠ i in late, i.p ∈ Q → c ≤ f i) : c * s ≤ m := by
  have many : ∀ᶠ k in ranges, s ≤ average (fun i => Q.indicator 1 i.p) k := eventually_ranges <| by
    filter_upwards [eventually_gt_atTop 0] with L hL
    refine .of_forall fun a => ((IsRange.tendsto_add atTop (-(a + L))).eventually (share L hL)).mono fun x k => ?_
    rw [show x + -(a + L) + L = x - a by ring] at k
    rwa [average_eq (fun p _ => Q.indicator 1 p) fun _ _ => rfl, primeMean, le_div_iff₀ hL]
  have le : ∀ᶠ i in late, c * Q.indicator 1 i.p ≤ f i := le.mono fun i k => by
    by_cases mem : i.p ∈ Q
    · simpa [mem] using k mem
    · simpa [mem] using nonneg i
  refine ge_of_tendsto h ?_
  filter_upwards [many, average_le le] with k a b
  exact (mul_le_mul_of_nonneg_left a hc).trans ((average_mul ..).ge.trans b)

end HasMean

end Joining

end FontaineMazurTheory.Monodromy
