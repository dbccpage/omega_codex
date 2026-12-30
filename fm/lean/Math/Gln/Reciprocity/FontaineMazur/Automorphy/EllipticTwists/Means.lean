import Gln.Reciprocity.FontaineMazur.Automorphy.EllipticTwists.Defs

noncomputable section

open NumberField Filter
open scoped ComplexConjugate

namespace FontaineMazurTheory.Automorphy.EllipticTwists

open Completion Completion.Descent Character Character.Euler

open Topology

variable {f f' : ℕ → ℝ} {b b' m : ℝ}

def MeanLE (f : ℕ → ℝ) (b : ℝ) : Prop := ∃ g, ∃ m ≤ b, PrimeMean g m ∧ ∀ p, f p ≤ g p

namespace MeanLE

theorem of_primeMean (h : PrimeMean f m) : MeanLE f m := ⟨f, m, le_rfl, h, fun _ => le_rfl⟩

theorem mono (h : MeanLE f b) (le : ∀ᶠ p in cofinite, p.Prime → f' p ≤ f p) (hb : b ≤ b') : MeanLE f' b' := by
  obtain ⟨g, m, hm, mean, bound⟩ := h
  exact ⟨fun p => max (g p) (f' p), m, hm.trans hb, mean.congr (le.mono fun p k hp => (max_eq_left ((k hp).trans (bound p))).symm),
    fun p => le_max_right ..⟩

theorem add : MeanLE f b → MeanLE f' b' → MeanLE (fun p => f p + f' p) (b + b')
  | ⟨_, _, le, mean, bound⟩, ⟨_, _, le', mean', bound'⟩ => ⟨_, _, add_le_add le le', mean.add mean', fun p => add_le_add (bound p) (bound' p)⟩

theorem const_mul (h : MeanLE f b) {c : ℝ} (hc : 0 ≤ c) : MeanLE (fun p => c * f p) (c * b) := by
  obtain ⟨g, m, le, mean, bound⟩ := h
  exact ⟨_, _, mul_le_mul_of_nonneg_left le hc, mean.const_mul c, fun p => mul_le_mul_of_nonneg_left (bound p) hc⟩

theorem sum {ι : Type} (s : Finset ι) {f : ι → ℕ → ℝ} {b : ι → ℝ} (h : ∀ i, MeanLE (f i) (b i)) :
    MeanLE (fun p => ∑ i ∈ s, f i p) (∑ i ∈ s, b i) := by
  choose g m le mean bound using h
  exact ⟨_, _, Finset.sum_le_sum fun i _ => le i, .sum s fun i _ => mean i, fun p => Finset.sum_le_sum fun i _ => bound i p⟩

theorem le (h : MeanLE f b) (hm : PrimeMean f m) : m ≤ b := by
  obtain ⟨g, _, le, mean, bound⟩ := h
  exact (hm.le mean (.of_forall fun p _ => bound p)).trans le

end MeanLE

theorem primeMean_of_near (h : ∀ δ > 0, ∃ g, PrimeMean g m ∧ MeanLE (fun p => |f p - g p|) δ) : PrimeMean f m := by
  have bounded : ∃ C, ∀ p, p.Prime → |f p| ≤ C := by
    obtain ⟨g, ⟨⟨C, hC⟩, -⟩, r, _, -, ⟨⟨D, hD⟩, -⟩, le⟩ := h 1 one_pos
    exact ⟨C + D, fun p hp => by linarith [hC p hp, hD p hp, le_abs_self (r p), (abs_sub_abs_le_abs_sub _ _).trans (le p)]⟩
  refine ⟨bounded, Metric.tendsto_nhds.2 fun ε pos => ?_⟩
  obtain ⟨g, hg, r, b, small, hr, le⟩ := h (ε / 4) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hg.2 _ (half_pos pos), hr.2.eventually_lt_const (show b < ε / 2 by linarith),
    Ioo_mem_nhdsGT one_lt_two] with s near lt hs
  have summable {f : ℕ → ℝ} : (∃ C, ∀ p, p.Prime → |f p| ≤ C) → Summable fun p : Nat.Primes => f p * ((p : ℕ) : ℝ) ^ (-s) := fun ⟨C, h⟩ =>
    ((Nat.Primes.summable_rpow.2 (neg_lt_neg hs.1)).mul_left C).of_norm_bounded fun p =>
      norm_mul_le_of_le (h p p.2) (Real.norm_of_nonneg (by positivity)).le
  have log : 0 ≤ Real.log (s - 1)⁻¹ := Real.log_nonneg ((one_le_inv₀ (sub_pos.2 hs.1)).2 (by linarith [hs.2]))
  refine (dist_triangle _ _ _).trans_lt ((add_lt_add (lt_of_le_of_lt ?_ lt) near).trans_eq (add_halves ε))
  rw [dist_eq_norm, ← sub_div, norm_div, Real.norm_of_nonneg log, ← (summable bounded).tsum_sub (summable hg.1)]
  refine div_le_div_of_nonneg_right (tsum_of_norm_bounded (summable hr.1).hasSum fun p => ?_) log
  rw [← sub_mul]
  exact norm_mul_le_of_le (le p) (Real.norm_of_nonneg (by positivity)).le

variable (F : Type) [Field F] [NumberField F]

def degreeOneAbove (p : ℕ) : Finset (Place F) := {v ∈ primesAbove F {p} | residueDegree v = 1}

theorem card_degreeOneAbove_le {p : ℕ} (hp : p.Prime) : (degreeOneAbove F p).card ≤ Module.finrank ℚ F :=
  (Finset.card_filter_le ..).trans <| (Finset.card_eq_sum_ones _).trans_le <|
    (Finset.sum_le_sum fun v _ => residueDegree_pos v).trans (sum_residueDegree_le F hp)

theorem exists_constant_form : ∃ f : RamanujanSelberg.Form F, ∀ v, RamanujanSelberg.Sat v f.φ {1} := by
  refine ⟨⟨1, one_pos, 1, continuous_const, fun _ _ => rfl, fun _ => ⟨1, by simp⟩, ⟨1, by simp⟩, fun i _ _ => by omega, one_ne_zero⟩,
    fun v => ⟨rfl, fun _ _ _ => rfl, fun ϖ _ i (le : i ≤ 1) g => ?_⟩⟩
  have orbit (t : GL (Fin 1) (v.adicCompletion F)) : MulAction.orbit (RamanujanSelberg.KO v 1) (t : _ ⧸ RamanujanSelberg.KO v 1) = {(t : _ ⧸ RamanujanSelberg.KO v 1)} := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨MulAction.mem_orbit_self _, ?_⟩
    rintro _ ⟨k, rfl⟩
    have comm : k.1 * t = t * k.1 := Units.ext (Matrix.ext (by simp [Matrix.mul_apply, mul_comm]))
    exact (congrArg QuotientGroup.mk comm).trans (QuotientGroup.mk_mul_of_mem _ k.2)
  rw [RamanujanSelberg.hecke, orbit, finsum_mem_singleton]
  interval_cases i <;> simp [Multiset.esymm, Multiset.powersetCard_one]

theorem primeMean_card_degreeOneAbove : PrimeMean (fun p => (degreeOneAbove F p).card) 1 := by
  obtain ⟨f, sat⟩ := exists_constant_form F
  simpa [HasInner, Descent.trace, satake_eq (sat _), degreeOneAbove] using hasInner_self (f := f) (.of_forall fun v => ⟨_, sat v, by simp⟩)

variable {F} in
theorem eventually_degreeOneAbove {P : Place F → Prop} (h : ∀ᶠ v in cofinite, P v) : ∀ᶠ p in cofinite, ∀ v ∈ degreeOneAbove F p, P v :=
  (eventually_above h).mono fun _ k v mem => k v (mem_primesAbove_singleton.1 (Finset.mem_filter.1 mem).1)

theorem frequently_residueDegree_eq_one : ∃ᶠ v : Place F in cofinite, residueDegree v = 1 := fun h => by
  have mean := primeMean_card_degreeOneAbove F
  have := mean.le (mean.const_mul 0) ((eventually_degreeOneAbove h).mono fun p k _ => by
    simp [Finset.eq_empty_of_forall_notMem fun v mem => k v mem (Finset.mem_filter.1 mem).2])
  linarith

end FontaineMazurTheory.Automorphy.EllipticTwists
