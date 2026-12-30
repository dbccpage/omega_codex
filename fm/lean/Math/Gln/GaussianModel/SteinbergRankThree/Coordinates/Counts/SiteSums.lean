import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.Defs
import Gln.GaussianModel.SteinbergRankThree.ArithmeticGroup.LevelsAndLattice
import Mathlib.NumberTheory.Padics.RingHoms

noncomputable section

namespace SteinbergRankThree.Coordinates.Sums
open Filter Topology MeasureTheory

variable [Datum] {f g : Addr → ℝ} {m : ℕ} {c : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]} {u : Addr} {ε : ℝ}

theorem one_lt : (1 : ℝ) < ℓ := mod_cast Datum.prime.out.one_lt

theorem coe_matrixLevelSubgroup (m) : (matricesWithRowsInSubgroup m : Set (Matrix (Fin 3) (Fin 3) ℚ_[ℓ])) = (Metric.closedBall 0 (ℓ ^ m) : Set (Fin 3 → Row)) :=
  Set.ext fun (a : Fin 3 → Row) => (mem_closedBall_zero_iff.trans (pi_norm_le_iff_of_nonneg (x := a) (by positivity))).symm

theorem finite {C : Set Addr} (h : IsCompact C) (m c) : {a : D | matL a - c ∈ matricesWithRowsInSubgroup m ∧ addr a ∈ C}.Finite := by
  have k : IsCompact (matricesWithRowsInSubgroup m : Set (Matrix (Fin 3) (Fin 3) ℚ_[ℓ])) := by rw [coe_matrixLevelSubgroup]; exact isCompact_closedBall (0 : Fin 3 → Row) _
  exact (finite_addr h (k.image (continuous_add_const c))).subset fun a p => ⟨p.2, _, p.1, by simp⟩

theorem exists_site (m c) : ∃ a : D, matL a - c ∈ matricesWithRowsInSubgroup m := by
  have k : IsOpen (matricesWithRowsInSubgroup m : Set (Matrix (Fin 3) (Fin 3) ℚ_[ℓ])) := AddSubgroup.isOpen_of_mem_nhds _ (g := 0) <| by
    rw [coe_matrixLevelSubgroup]; exact Metric.closedBall_mem_nhds (0 : Fin 3 → Row) (pow_pos (one_pos.trans one_lt) _)
  exact denseRange_matL.exists_mem_open (k.preimage (continuous_sub_right c)) ⟨c, by simp⟩

theorem eventually_site {V : Set Addr} (h : V ∈ 𝓝 0) : ∀ᶠ m in atTop, ∀ c u, ∃ a : D, matL a - c ∈ matricesWithRowsInSubgroup m ∧ addr a - u ∈ V := by
  obtain ⟨C, k, e⟩ := exists_compact_matL h
  obtain ⟨r, l⟩ := (IsCompact.isBounded (α := Fin 3 → Row) k).exists_norm_le
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt one_lt).eventually_ge_atTop r] with m p c u
  obtain ⟨a, x, y⟩ := e (-u) (-c)
  rw [← sub_eq_add_neg] at x y
  exact ⟨a, fun j => ((norm_le_pi_norm _ j).trans (l _ y)).trans p, x⟩

theorem existsUnique_digit {x : ℚ_[ℓ]} (h : ‖x‖ ≤ ℓ ^ m) : ∃! k : ZMod (ℓ ^ m), ‖x - k.val / ℓ ^ m‖ ≤ 1 := by
  have p := pow_pos (one_pos.trans one_lt) m
  have n : (ℓ : ℚ_[ℓ]) ≠ 0 := NeZero.ne _
  let y : ℤ_[ℓ] := ⟨x * ℓ ^ m, by rwa [norm_mul, norm_pow, Padic.norm_p, inv_pow, mul_inv_le_iff₀ p, one_mul]⟩
  suffices ∀ k : ZMod (ℓ ^ m), ‖x - k.val / ℓ ^ m‖ ≤ 1 ↔ y.toZModPow m = k by simp only [this, existsUnique_eq']
  intro k
  have := PadicInt.norm_le_pow_iff_mem_span_pow (y - (k.val : ℤ_[ℓ])) m
  rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast, ZMod.natCast_zmod_val, sub_eq_zero] at this
  rw [← this, sub_div' (pow_ne_zero _ n), norm_div, div_le_one (norm_pos_iff.2 (pow_ne_zero _ n)), Padic.norm_p_pow]; rfl

theorem mem_iff : c ∈ matricesWithRowsInSubgroup m ↔ ∀ i j, ‖c i j‖ ≤ ℓ ^ m := forall_congr' fun _ => pi_norm_le_iff_of_nonneg (by positivity)

open Classical in
def sum (m : ℕ) (f : Addr → ℝ) (c : Matrix (Fin 3) (Fin 3) ℚ_[ℓ]) (u : Addr) : ℝ := ∑' a : D, if matL a - c ∈ matricesWithRowsInSubgroup m then f (addr a + u) else 0

open Classical in
theorem exists_finset (s : HasCompactSupport f) {C : Set Addr} (h : IsCompact C) (m c) :
    ∃ t : Finset D, ∀ u ∈ C, ∀ a ∉ t, (if matL a - c ∈ matricesWithRowsInSubgroup m then f (addr a + u) else 0) = 0 := by
  refine ⟨(finite ((IsCompact.prod s h).image continuous_sub) m c).toFinset, fun u k a n => ite_eq_right_iff.2 fun p => by_contra fun z => n ?_⟩
  exact (Set.Finite.mem_toFinset _).2 ⟨p, (_, u), ⟨subset_tsupport f z, k⟩, by simp⟩

open Classical in
theorem hasSum (s : HasCompactSupport f) (m c u) : HasSum (fun a : D => if matL a - c ∈ matricesWithRowsInSubgroup m then f (addr a + u) else 0) (sum m f c u) :=
  let ⟨_, h⟩ := exists_finset s (isCompact_singleton (x := u)) m c
  (summable_of_ne_finset_zero (h u rfl)).hasSum

theorem finsum_eq (s : HasCompactSupport f) (m c u) : ∑ᶠ (a : D) (_ : matL a - c ∈ matricesWithRowsInSubgroup m), f (addr a + u) = sum m f c u := by
  classical
  obtain ⟨t, h⟩ := exists_finset s (isCompact_singleton (x := u)) m c
  rw [sum, tsum_eq_sum (h u rfl)]; simp only [finsum_eq_if]
  exact finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 (h u rfl))

theorem sum_translate {b : D} (h : matL b - c ∈ matricesWithRowsInSubgroup m) (f u) : sum m f c u = sum m f 0 (addr b + u) := by
  classical
  rw [sum, ← (Equiv.addRight b).tsum_eq]
  simp only [Equiv.coe_addRight, map_add, add_sub_assoc, add_mem_cancel_right h, sum, sub_zero, add_assoc]

theorem continuous_sum (h : Continuous f) (s : HasCompactSupport f) (m c) : Continuous (sum m f c) := continuous_iff_continuousAt.2 fun u => by
  obtain ⟨C, k, n⟩ := exists_compact_mem_nhds u
  obtain ⟨t, e⟩ := exists_finset s k m c
  refine .congr ?_ (mem_of_superset n fun v p => (tsum_eq_sum (e v p)).symm)
  exact (continuous_finsetSum _ fun a _ => by split_ifs <;> fun_prop).continuousAt

theorem sum_mem (s : HasCompactSupport f) {x y : ℝ} (h : ∀ u, sum 0 f 0 u ∈ Set.Icc x y) (m u) :
    sum m f 0 u ∈ Set.Icc (ℓ ^ (9 * m) * x) (ℓ ^ (9 * m) * y) := by
  let c (k : Fin 3 → Fin 3 → ZMod (ℓ ^ m)) : Matrix (Fin 3) (Fin 3) ℚ_[ℓ] := fun i j => (k i j).val / ℓ ^ m
  have cm k : c k ∈ matricesWithRowsInSubgroup m := mem_iff.2 fun i j => by
    rw [norm_div, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (IsUltrametricDist.norm_natCast_le_one ..)
  have e : sum m f 0 u = ∑ k, sum 0 f (c k) u := by
    refine .trans (tsum_congr fun a => ?_) (hasSum_sum fun k _ => hasSum s 0 (c k) u).tsum_eq
    rw [sub_zero]; split_ifs with p
    · choose k x y using fun i j => existsUnique_digit (mem_iff.1 p i j)
      rw [Fintype.sum_eq_single k, ite_eq_left (mem_iff.2 (by rw [pow_zero]; exact x))]
      exact fun l n => ite_eq_right fun q => n (funext₂ fun i j => y i j _ ((mem_iff.1 q i j).trans_eq (pow_zero _)))
    · refine (Finset.sum_eq_zero fun k _ => ite_eq_right fun q => p ?_).symm
      simpa using add_mem (mem_iff.2 fun i j => (mem_iff.1 q i j).trans (pow_le_pow_right₀ one_lt.le m.zero_le)) (cm k)
  have l k : sum 0 f (c k) u ∈ Set.Icc x y := by rw [sum_translate (exists_site 0 (c k)).choose_spec]; exact h _
  have n (x : ℝ) : ℓ ^ (9 * m) * x = ∑ _ : Fin 3 → Fin 3 → ZMod (ℓ ^ m), x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi_const, Fintype.card_pi_const, ZMod.card, nsmul_eq_mul]; push_cast; ring
  rw [e, n, n]; exact ⟨Finset.sum_le_sum fun k _ => (l k).1, Finset.sum_le_sum fun k _ => (l k).2⟩

theorem exists_cell : ∃ C : Set Addr, IsCompact C ∧ ∀ u, ∃ v ∈ C, ∀ f, sum 0 f 0 u = sum 0 f 0 v := by
  obtain ⟨C, k, e⟩ := exists_compact_addr (V := matricesWithRowsInSubgroup 0) (by rw [coe_matrixLevelSubgroup]; exact Metric.closedBall_mem_nhds (0 : Fin 3 → Row) (by simp))
  exact ⟨C, k, fun u => let ⟨a, x, y⟩ := e u 0; ⟨_, x, fun f => sum_translate (by simpa using y) f u⟩⟩

theorem exists_bump {C : Set Addr} (h : IsCompact C) : ∃ g : Addr → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ u, 0 ≤ g u) ∧ ∀ u ∈ C, g u = 1 :=
  let ⟨g, a, _, s, p⟩ := exists_continuous_one_zero_of_isCompact h isClosed_empty (by simp)
  ⟨g, g.continuous, s, fun u => (p u).1, a⟩

theorem exists_sum_le (h : Continuous f) (s : HasCompactSupport f) : ∃ y : ℝ, ∀ m u, sum m f 0 u ≤ ℓ ^ (9 * m) * y := by
  obtain ⟨C, k, e⟩ := exists_cell
  obtain ⟨y, l⟩ := k.exists_bound_of_continuousOn (continuous_sum h s 0 0).continuousOn
  exact ⟨y, fun m u => (sum_mem s (x := -y) (fun u => let ⟨v, p, e⟩ := e u; e f ▸ abs_le.1 (l v p)) m u).2⟩

theorem exists_unity : ∃ g : Addr → ℝ, Continuous g ∧ HasCompactSupport g ∧ (∀ u, 0 ≤ g u) ∧ ∀ m u, sum m g 0 u = ℓ ^ (9 * m) := by
  obtain ⟨C, k, e⟩ := exists_cell
  obtain ⟨g, h, s, p, one⟩ := exists_bump k
  have pos u : 0 < sum 0 g 0 u := by
    obtain ⟨v, q, e⟩ := e u
    rw [e]; exact lt_of_lt_of_le (by simp [one v q]) (le_hasSum (hasSum s 0 0 v) 0 fun a _ => by split_ifs; exacts [p _, le_rfl])
  have s' : HasCompactSupport fun u => g u / sum 0 g 0 u := s.mul_right
  refine ⟨fun u => g u / sum 0 g 0 u, h.div (continuous_sum h s 0 0) fun u => (pos u).ne', s', fun u => div_nonneg (p u) (pos u).le, fun m u => ?_⟩
  suffices ∀ u, sum 0 (fun u => g u / sum 0 g 0 u) 0 u = 1 by simpa using sum_mem s' (x := 1) (y := 1) (by simpa) m u
  intro u
  rw [← div_self (pos u).ne', ← ((hasSum s 0 0 u).div_const _).tsum_eq]
  refine tsum_congr fun a => ?_
  split_ifs with q
  · rw [sum_translate q g u]
  · simp

theorem eventually_oscillation (h : Continuous f) (s : HasCompactSupport f) (hε : 0 < ε) :
    ∀ᶠ m in atTop, ∀ c u v, |sum m f c u - sum m f 0 v| ≤ ℓ ^ (9 * m) * ε := by
  obtain ⟨W, k, n⟩ := exists_compact_mem_nhds (0 : Addr)
  have k := (IsCompact.prod s k).image continuous_sub
  obtain ⟨g, hg, sg, p, one⟩ := exists_bump k
  obtain ⟨y, card⟩ := exists_sum_le hg sg
  obtain ⟨δ, hδ, l⟩ := exists_pos_mul_lt hε y
  have near := k.eventually_forall_of_forall_eventually (x₀ := 0) (P := fun w x => |f (x + w) - f x| < δ) fun x _ =>
    ((h.comp (continuous_snd.add continuous_fst)).sub (h.comp continuous_snd)).abs.continuousAt.eventually_lt continuousAt_const (by simpa)
  filter_upwards [eventually_site (inter_mem n near)] with m dense c u v
  obtain ⟨b, d, q, near⟩ := dense c (v - u)
  rw [sum_translate d, show addr b + u = v + (addr b - (v - u)) by abel]
  generalize addr b - (v - u) = w at *
  have key x : |f (x + w) - f x| ≤ g x * δ := by
    by_cases i : x ∈ (fun p : Addr × Addr => p.1 - p.2) '' tsupport f ×ˢ W
    · rw [one x i, one_mul]; exact (near x i).le
    · rw [show f x = 0 from by_contra fun z => i ⟨(_, 0), ⟨subset_tsupport f z, mem_of_mem_nhds n⟩, sub_zero _⟩,
        show f (x + w) = 0 from by_contra fun z => i ⟨(_, w), ⟨subset_tsupport f z, q⟩, by simp⟩]
      simpa using mul_nonneg (p x) hδ.le
  refine (((hasSum s m 0 (v + w)).sub (hasSum s m 0 v)).norm_le_of_bounded ((hasSum sg m 0 v).mul_right δ) fun a => ?_).trans ?_
  · split_ifs
    · rw [← add_assoc]; exact key _
    · simp
  · grw [card, mul_assoc, l]

open Classical in
theorem integral_mul_sum (hf : Continuous f) (sf : HasCompactSupport f) (hg : Continuous g) (sg : HasCompactSupport g) (m) :
    ∫ u, g u * sum m f 0 u = ∑' a : D, if matL a ∈ matricesWithRowsInSubgroup m then ∫ u, g u * f (addr a + u) else 0 := by
  obtain ⟨t, e⟩ := exists_finset sf sg m 0
  have z u a (n : a ∉ t) : g u * (if matL a - 0 ∈ matricesWithRowsInSubgroup m then f (addr a + u) else 0) = 0 :=
    mul_eq_zero.2 (or_iff_not_imp_left.2 fun z => e u (subset_tsupport g z) a n)
  simp only [sum, ← tsum_mul_left, fun u => tsum_eq_sum (L := .unconditional _) (z u)]
  rw [integral_finsetSum, ← tsum_eq_sum (L := .unconditional _) fun a n => by simp only [z _ a n, integral_zero]]
  · exact tsum_congr fun a => by by_cases h : matL a ∈ matricesWithRowsInSubgroup m <;> simp [h]
  · exact fun a _ => Continuous.integrable_of_hasCompactSupport (by split_ifs <;> fun_prop) sg.mul_right

theorem integral_comm (hf : Continuous f) (sf : HasCompactSupport f) (hg : Continuous g) (sg : HasCompactSupport g) (m) :
    ∫ u, g u * sum m f 0 u = ∫ u, f u * sum m g 0 u := by
  classical
  rw [integral_mul_sum hf sf hg sg, integral_mul_sum hg sg hf sf, ← (Equiv.neg D).tsum_eq]
  refine tsum_congr fun a => ?_
  rw [← integral_add_left_eq_self _ (addr a)]; simp [mul_comm]

theorem exists_density : ∃ d > (0 : ℝ), ∀ f : Addr → ℝ, Continuous f → HasCompactSupport f → ∀ ε > 0, ∀ᶠ m : ℕ in atTop, ∀ c u,
    |(∑ᶠ (a : D) (_ : matL a - c ∈ matricesWithRowsInSubgroup m), f (addr a + u)) / (ℓ : ℝ) ^ (9 * m) - d * ∫ v, f v| ≤ ε := by
  obtain ⟨g, hg, sg, p, one⟩ := exists_unity
  obtain ⟨x, n⟩ : ∃ x, g x ≠ 0 := by by_contra! z; simpa [sum, z] using one 0 0
  have pos : 0 < ∫ u, g u := hg.integral_pos_of_hasCompactSupport_nonneg_nonzero sg p n
  have i : Integrable g := hg.integrable_of_hasCompactSupport sg
  refine ⟨_, inv_pos.2 pos, fun f hf sf ε hε => (eventually_oscillation hf sf hε).mono fun m o c u => ?_⟩
  have q := pow_pos (one_pos.trans one_lt) (9 * m)
  have := norm_integral_le_of_norm_le (f := fun v => g v * sum m f c u - g v * sum m f 0 v) (i.mul_const (ℓ ^ (9 * m) * ε)) <| .of_forall fun v => by
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg (p v)]; exact mul_le_mul_of_nonneg_left (o c u v) (p v)
  rw [integral_sub (i.mul_const _) (g := fun v => g v * sum m f 0 v) ((hg.mul (continuous_sum hf sf m 0)).integrable_of_hasCompactSupport sg.mul_right),
    integral_comm hf sf hg sg] at this
  simp only [one, integral_mul_const, Real.norm_eq_abs] at this
  rw [← mul_assoc, ← div_le_iff₀' (mul_pos pos q), ← abs_of_pos (mul_pos pos q), ← abs_div] at this
  rw [finsum_eq sf]; convert this using 2; field_simp

end SteinbergRankThree.Coordinates.Sums
