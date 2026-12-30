import Gln.Motives.AbelianVarieties.Model.Matrix.Size

noncomputable section
namespace ShtukaTheory.Theta.Mx
open Filter

namespace Approx

theorem exists_net (v : AlgebraicPrime) (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : Set Qbar, R.Finite ∧ (∀ r ∈ R, r ∈ K) ∧ ∀ x ∈ K, v.abs x ≤ 1 → ∃ r ∈ R, v.abs (x - r) ≤ δ := by
  have key (F : Type) {M : Type} [NontriviallyNormedField F] [LocallyCompactSpace F] [CharZero F] [NormedField M]
      [CharZero M] [NormedAlgebra F M] (a : ∃ σ : Qbar →+* M, ∀ x, v.abs x = ‖σ x‖) :
      ∃ R : Set Qbar, R.Finite ∧ (∀ r ∈ R, r ∈ K) ∧ ∀ x ∈ K, v.abs x ≤ 1 → ∃ r ∈ R, v.abs (x - r) ≤ δ := by
    obtain ⟨σ, e⟩ := a
    let b := Module.finBasis ℚ K
    let V := Submodule.span F (Set.range fun i => σ (b i))
    have : FiniteDimensional F V := FiniteDimensional.span_of_finite F (Set.finite_range _)
    have : ProperSpace V := FiniteDimensional.proper F V
    have mem (x : K) : σ x ∈ V := by
      have hx : x ∈ Submodule.span ℚ (Set.range b) := b.mem_span x
      induction hx using Submodule.span_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact Submodule.subset_span ⟨i, rfl⟩
      | zero => simp
      | add y z _ _ hy hz => simpa using V.add_mem hy hz
      | smul q y _ hy =>
        have := V.smul_mem (q : F) hy
        rw [Algebra.smul_def, map_ratCast, ← map_ratCast σ, ← map_mul] at this
        have e : ((q • y : K) : Qbar) = q * y := by rw [Rat.smul_def]; simp
        rwa [e]
    have tb : TotallyBounded (σ '' {x | x ∈ K ∧ v.abs x ≤ 1}) := by
      refine ((isCompact_closedBall (0 : V) 1).image continuous_subtype_val).totallyBounded.subset ?_
      rintro _ ⟨x, ⟨hx, le⟩, rfl⟩
      exact ⟨⟨σ x, mem ⟨x, hx⟩⟩, by simpa [e] using le, rfl⟩
    obtain ⟨t, sub, fin, cov⟩ := Metric.finite_approx_of_totallyBounded tb δ hδ
    refine ⟨σ ⁻¹' t, fin.preimage σ.injective.injOn, fun r hr => ?_, fun x hx le => ?_⟩
    · obtain ⟨y, hy, k⟩ := sub hr
      exact σ.injective k ▸ hy.1
    · obtain ⟨y, hy, k⟩ := Set.mem_iUnion₂.1 (cov ⟨x, ⟨hx, le⟩, rfl⟩)
      obtain ⟨r, -, rfl⟩ := sub hy
      exact ⟨r, hy, by rw [e, map_sub, ← dist_eq_norm]; exact le_of_lt k⟩
  rcases v.zero_or_prime with e | e
  · exact key ℂ (AlgebraicPrime.exists_complex e)
  · have := Fact.mk e
    exact key ℚ_[v.p] (AlgebraicPrime.exists_padic rfl)

theorem eventually_abs_le_one (x : Qbar) : ∀ᶠ p in cofinite, ∀ w : AlgebraicPrime, w.p = p → w.abs x ≤ 1 := by
  have : IsAlgebraic ℤ x := (IsFractionRing.isAlgebraic_iff ℤ ℚ Qbar).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨m, ne, hm⟩ := this.exists_integral_multiple
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop m.natAbs] with p hp w e
  subst e
  have pr : w.p.Prime := w.zero_or_prime.resolve_left (by omega)
  have := AlgebraicPrime.abs_le_one pr hm
  rwa [zsmul_eq_mul, map_mul, AlgebraicPrime.abs_intCast_eq_one pr, one_mul] at this
  exact fun k => hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.2 ne) (Int.natCast_dvd.1 k))

theorem exists_bounds {R : Set Qbar} (fin : R.Finite) : ∃ (S : Finset ℕ) (M : ℝ), 0 ∈ S ∧ 1 ≤ M ∧
    (∀ r ∈ R, ∀ w : AlgebraicPrime, w.p ∉ S → w.abs r ≤ 1) ∧ ∀ r ∈ R, ∀ w : AlgebraicPrime, w.abs r ≤ M := by
  have a := (eventually_all_finite fin).2 fun r _ => eventually_abs_le_one r
  let S := insert 0 (eventually_cofinite.1 a).toFinset
  have hS : ∀ r ∈ R, ∀ w : AlgebraicPrime, w.p ∉ S → w.abs r ≤ 1 := fun r hr w hw => by
    by_contra k
    exact hw (Finset.mem_insert_of_mem ((Set.Finite.mem_toFinset _).2 fun h => k (h r hr w rfl)))
  obtain ⟨M, hM⟩ := (fin.biUnion fun r _ => (AlgebraicPrime.locConst_abs r).finite_image S).bddAbove
  refine ⟨S, max 1 M, Finset.mem_insert_self _ _, le_max_left _ _, hS, fun r hr w => ?_⟩
  by_cases k : w.p ∈ S
  · exact le_max_of_le_right (hM (Set.mem_biUnion hr ⟨w, k, rfl⟩))
  · exact le_max_of_le_left (hS r hr w k)

theorem exists_rat_abs_le (v : AlgebraicPrime) {ε : ℝ} (hε : 0 < ε) : ∃ q : ℚ, q ≠ 0 ∧ v.abs q ≤ ε := by
  have : ∃ q : ℚ, q ≠ 0 ∧ v.abs q < 1 := by
    rcases v.zero_or_prime with e | e
    · exact ⟨2⁻¹, by norm_num, by rw [AlgebraicPrime.abs_ratCast_infinite e, abs_lt]; norm_num⟩
    · refine ⟨v.p, mod_cast e.ne_zero, ?_⟩
      rw [Rat.cast_natCast, AlgebraicPrime.abs_p e]
      exact inv_lt_one_of_one_lt₀ (mod_cast e.one_lt)
  obtain ⟨q, ne, lt⟩ := this
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε lt
  exact ⟨q ^ n, pow_ne_zero _ ne, by rw [Rat.cast_pow, map_pow]; exact hn.le⟩

theorem exists_approx (v : AlgebraicPrime) (K : IntermediateField ℚ Qbar) [FiniteDimensional ℚ K] (c d : ℝ) :
    ∃ (S : Finset ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (n : ℕ), ∀ x ∈ K, v.abs x ≤ Real.exp (n * c) → ∃ y ∈ K,
      v.abs (x - y) ≤ Real.exp (n * d) ∧ (∀ w : AlgebraicPrime, w.p ∉ S → w.abs y ≤ 1) ∧ ∀ w : AlgebraicPrime, w.abs y ≤ Real.exp (n * C) := by
  obtain ⟨q, ne, hq⟩ := exists_rat_abs_le v (lt_min (Real.exp_pos (-c)) (Real.exp_pos d))
  obtain ⟨π, hπ⟩ : ∃ π : Qbar, π = q := ⟨_, rfl⟩
  have πK : π ∈ K := hπ ▸ SubfieldClass.ratCast_mem K q
  have π0 : π ≠ 0 := hπ ▸ Rat.cast_ne_zero.2 ne
  rw [← hπ] at hq
  have pos := v.abs.pos π0
  obtain ⟨R, fin, RK, net⟩ := exists_net v K pos
  obtain ⟨S, M, zero, one, hS, hM⟩ := exists_bounds ((fin.insert π⁻¹).insert π)
  simp only [Set.forall_mem_insert] at hS hM
  have M0 : 0 < M := by linarith
  have expand (N : ℕ) : ∀ x ∈ K, v.abs x ≤ 1 → ∃ y ∈ K,
      v.abs (x - y) ≤ v.abs π ^ N ∧ (∀ w : AlgebraicPrime, w.p ∉ S → w.abs y ≤ 1) ∧ ∀ w : AlgebraicPrime, w.abs y ≤ (2 * M) ^ N := by
    induction N with
    | zero => exact fun x _ le => ⟨0, zero_mem _, by simpa using le, by simp, by simp⟩
    | succ N ih =>
      intro x hx le
      obtain ⟨r, hr, k⟩ := net x hx le
      obtain ⟨y, hy, a, b, t⟩ := ih ((x - r) / π) (div_mem (sub_mem hx (RK r hr)) πK)
        (by rw [map_div₀, div_le_one pos]; exact k)
      refine ⟨r + y * π, add_mem (RK r hr) (mul_mem hy πK), ?_, fun w hw => ?_, fun w => ?_⟩
      · have : x - (r + y * π) = ((x - r) / π - y) * π := by field_simp; ring
        rw [this, map_mul, pow_succ]
        gcongr
      · have pr : w.p.Prime := w.zero_or_prime.resolve_left fun e => hw (e ▸ zero)
        refine (AlgebraicPrime.isNonarchimedean pr _ _).trans (max_le (hS.2.2 r hr w hw) ?_)
        rw [map_mul]
        exact mul_le_one₀ (b w hw) (w.abs.nonneg _) (hS.1 w hw)
      · have h1 : 1 ≤ (2 * M) ^ N := one_le_pow₀ (by linarith)
        have h2 := mul_le_mul (t w) (hM.1 w) (w.abs.nonneg _) (by positivity)
        have h3 := w.abs.add_le r (y * π)
        rw [map_mul] at h3
        rw [pow_succ]
        nlinarith [hM.2.2 r hr w]
  refine ⟨S, Real.log ((2 * M) ^ 2 * M), Real.log_nonneg (by nlinarith [mul_le_mul one one zero_le_one M0.le]),
    fun n x hx le => ?_⟩
  obtain ⟨y, hy, a, b, t⟩ := expand (2 * n) (x * π ^ n) (mul_mem hx (pow_mem πK n)) (by
    rw [map_mul, map_pow]
    refine (mul_le_mul le (pow_le_pow_left₀ pos.le (hq.trans (min_le_left _ _)) n) (by positivity)
      (by positivity)).trans_eq ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    simp)
  refine ⟨y * π⁻¹ ^ n, mul_mem hy (pow_mem (inv_mem πK) n), ?_, fun w hw => ?_, fun w => ?_⟩
  · have : x - y * π⁻¹ ^ n = (x * π ^ n - y) / π ^ n := by rw [inv_pow]; field_simp
    rw [this, map_div₀, map_pow, div_le_iff₀ (by positivity), Real.exp_nat_mul]
    refine a.trans ?_
    rw [two_mul, pow_add]
    gcongr
    exact hq.trans (min_le_right _ _)
  · rw [map_mul, map_pow]
    exact mul_le_one₀ (b w hw) (by positivity) (pow_le_one₀ (w.abs.nonneg _) (hS.2.1 w hw))
  · rw [map_mul, map_pow, Real.exp_nat_mul, Real.exp_log (by positivity), mul_pow, ← pow_mul]
    exact mul_le_mul (t w) (pow_le_pow_left₀ (w.abs.nonneg _) (hM.2.1 w) n) (by positivity) (by positivity)

end Approx

theorem Small.exists_admissible {X Y : Space} {v : AlgebraicPrime} {c : ℝ} {A : Mat X Y} (h : Small v c A) (d : ℝ) :
    ∃ A' : Mat X Y, Admissible A' ∧ Small v d fun D => A D - A' D := by
  obtain ⟨K, _, hK⟩ := h.field
  obtain ⟨S, C, -, k⟩ := Approx.exists_approx v K (c + 1) d
  choose! y yK near int le using k
  have ev : ∀ᶠ D : ℕ in atTop, ∀ i j, A D i j ∈ K ∧ v.abs (A D i j) ≤ Real.exp ((D ^ 2 : ℕ) * (c + 1)) := by
    filter_upwards [hK, h.le 1 one_pos] with D a b i j
    exact ⟨a i j, by simpa using b i j⟩
  refine ⟨fun D => .of fun i j => y (D ^ 2) (A D i j), ⟨fun w => if w.p ∈ S then C else 0,
    ⟨AlgebraicPrime.locConst_p fun p => if p ∈ S then C else 0, S, fun w hw => if_neg hw⟩,
    ⟨S, ev.mono fun D e w hw i j => int _ _ (e i j).1 (e i j).2 w hw⟩, fun w => ?_⟩, ?_⟩
  · refine .of_le K 1 (ev.mono fun D e i j => ⟨yK _ _ (e i j).1 (e i j).2, ?_⟩)
    split_ifs with hw
    · simpa using le _ _ (e i j).1 (e i j).2 w
    · simpa using int _ _ (e i j).1 (e i j).2 w hw
  · refine .of_le K 1 (ev.mono fun D e i j => ⟨sub_mem (e i j).1 (yK _ _ (e i j).1 (e i j).2), ?_⟩)
    simpa using near _ _ (e i j).1 (e i j).2

end ShtukaTheory.Theta.Mx
