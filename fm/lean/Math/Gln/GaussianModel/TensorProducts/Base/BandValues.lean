import Gln.GaussianModel.TensorProducts.Base.Defs

noncomputable section
namespace GaussianTensorProducts
open Grand Grand.Limit Real Set
open FormsAsCovers.Graph (IsProgression)
open scoped ContDiff

variable {a b δ σ s ρ α L M : ℝ} {ψ χ : ℝ → ℝ}

@[fun_prop] theorem contDiff_plateau {k : ℕ∞} : ContDiff ℝ k (plateau a b δ) := by unfold plateau; fun_prop

theorem plateau_nonneg (l : a ≤ b) (d : 0 < δ) : 0 ≤ plateau a b δ σ :=
  sub_nonneg.2 (smoothTransition.monotone (le_add_of_le_of_nonneg (by gcongr) zero_le_one))

theorem plateau_le_one : plateau a b δ σ ≤ 1 := (sub_le_self _ (smoothTransition.nonneg _)).trans (smoothTransition.le_one _)

theorem plateau_eq_one (d : 0 < δ) (l : a ≤ σ) (u : σ ≤ b) : plateau a b δ σ = 1 := by
  rw [plateau, smoothTransition.one_of_one_le (le_add_of_nonneg_left (div_nonneg (sub_nonneg.2 l) d.le)),
    smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 u) d.le), sub_zero]

theorem plateau_ne_zero (l : a ≤ b) (d : 0 < δ) (h : plateau a b δ σ ≠ 0) : σ ∈ Ioo (a - δ) (b + δ) := by
  rw [plateau, div_add_one d.ne'] at h
  constructor <;> contrapose! h
  · rw [smoothTransition.zero_of_nonpos, smoothTransition.zero_of_nonpos, sub_self] <;> exact div_nonpos_of_nonpos_of_nonneg (by linarith) d.le
  · rw [smoothTransition.one_of_one_le, smoothTransition.one_of_one_le, sub_self] <;> exact (one_le_div d).2 (by linarith)

theorem plateau_sub (t) : plateau a b δ (σ - t) = plateau (a + t) (b + t) δ σ := by simp only [plateau, sub_sub, add_comm t]

theorem plateau_compact (l : a ≤ b) (d : 0 < δ) : HasCompactSupport (plateau a b δ) :=
  .of_support_subset_isCompact isCompact_Icc fun _ h => Ioo_subset_Icc_self (plateau_ne_zero l d h)

variable {I P : Type} {n : I → ℕ} [Factors I n P] {p : P} {q : ℕ} {S : Finset ℕ}

theorem tau_nonneg (p : P) (σ) : 0 ≤ tau p σ := FormsAsCovers.Graph.GraphBandOrders.densityTime_nonneg ..

theorem z_of_tau (h : tau p σ ≠ 0) : z p = 0 := (isFinite_of_dwell h).1

theorem z'_of_tau (h : tau p σ ≠ 0) : z' p = 0 := (isFinite_of_dwell h).2

theorem tau_flow (t) (p : P) (σ) : tau (flow t p) σ = tau p (σ + t) := by rw [tau, det_flow, dwell_dilation]

theorem zp'_pos_iff (pr : q.Prime) (h : tau p σ ≠ 0) : 0 < zp' q p ↔ 0 < zp q p := by
  obtain ⟨r, k, a, b⟩ | ⟨e, -⟩ := dwell_cases h
  · exact ⟨fun l => (leg_eq_of_zp_pos k b).symm.trans (leg_eq_of_zp_pos pr l) ▸ a, fun l => (leg_eq_of_zp_pos k a).symm.trans (leg_eq_of_zp_pos pr l) ▸ b⟩
  · rw [zp, zp', (e q pr).1, (e q pr).2]

theorem progression (pr : q.Prime) (o : 0 < zp q p) (h : tau p σ ≠ 0) : IsProgression (tau p) (log q) (zp q p) (zp' q p) :=
  isProgression_dwell pr o ((zp'_pos_iff pr h).2 o)

theorem tau_ne_zero_iff (pr : q.Prime) (o : 0 < zp q p) (h : tau p σ ≠ 0) : tau p s ≠ 0 ↔ ∃ k : ℤ, s = σ + k * log q := by
  obtain ⟨r, e⟩ := (progression pr o h).support
  obtain ⟨j, rfl⟩ := (e σ).1 h
  exact (e s).trans ⟨fun ⟨k, e⟩ => ⟨k - j, by rw [e]; push_cast; ring⟩, fun ⟨k, e⟩ => ⟨k + j, by rw [e]; push_cast; ring⟩⟩

theorem zp'_of_branch (pr : q.Prime) (o : 0 < zp q p) (h : zp q p < tau p σ) : zp' q p = exp σ * zp q p := by
  rw [← (progression pr o (o.trans h).ne').eq ((min_le_left ..).trans_lt h), ← mul_assoc, ← exp_add]; simp

theorem tau_eq_min (pr : q.Prime) (o : 0 < zp q p) (h : tau p σ ≠ 0) (l : tau p σ ≤ zp q p) : tau p σ = min (zp q p) (exp (-σ) * zp' q p) :=
  ((progression pr o h).le h).eq_of_not_lt' fun k => l.not_gt (by rwa [(progression pr o h).eq k, min_self] at k)

theorem tau_of_branch (pr : q.Prime) (o : 0 < zp q p) (h : zp q p < tau p σ) (k : tau p s ≠ 0) (ne : s ≠ σ) : tau p s = min 1 (exp (σ - s)) * zp q p := by
  have e := zp'_of_branch pr o h
  rw [tau_eq_min pr o k (not_lt.1 fun l => ne (exp_injective (mul_right_cancel₀ o.ne' ((zp'_of_branch pr o l).symm.trans e)))), e,
    min_mul_of_nonneg _ _ o.le, one_mul, ← mul_assoc, ← exp_add, neg_add_eq_sub]

theorem tau_le_of_branch (pr : q.Prime) (o : 0 < zp q p) (h : zp q p < tau p σ) (ne : s ≠ σ) : tau p s ≤ zp q p := by
  obtain e | k := eq_or_ne (tau p s) 0
  · exact e.trans_le o.le
  exact (tau_of_branch pr o h k ne).trans_le (mul_le_of_le_one_left o.le (min_le_left ..))

theorem exists_prime_of_tau (h : tau p σ ≠ 0) (k : tau p s ≠ 0) (ne : s ≠ σ) : ∃ q : ℕ, q.Prime ∧ 0 < zp q p ∧ log q ≤ |s - σ| := by
  obtain ⟨q, pr, o, -⟩ := (dwell_cases h).resolve_right fun e => k (e.2 s ne)
  obtain ⟨j, rfl⟩ := (tau_ne_zero_iff pr o h).1 k
  refine ⟨q, pr, o, ?_⟩
  rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (log_natCast_nonneg q)]
  exact le_mul_of_one_le_left (log_natCast_nonneg q) (mod_cast Int.one_le_abs (by rintro rfl; simp at ne))

theorem Base.injOn_tau (p : P) (a) : InjOn (fun σ => ⌊2 * (σ - a)⌋₊) {σ | a ≤ σ ∧ tau p σ ≠ 0} := fun σ h s k (e : ⌊_⌋₊ = ⌊_⌋₊) => by
  have x := Nat.lt_floor_add_one (2 * (σ - a))
  have y := Nat.floor_le (a := 2 * (σ - a)) (by linarith [h.1])
  have x' := Nat.lt_floor_add_one (2 * (s - a))
  have y' := Nat.floor_le (a := 2 * (s - a)) (by linarith [k.1])
  rw [e] at x y
  exact dwell_apart h.2 k.2 (abs_lt.2 ⟨by linarith, by linarith⟩)

theorem exists_graphs (p : P) (l : a ≤ b) : ∃ T : Finset ℝ, T.card ≤ 2 * (b - a) + 1 ∧ ∀ σ, σ ∈ T ↔ σ ∈ Icc a b ∧ tau p σ ≠ 0 := by
  have i := (Base.injOn_tau p a).mono (s₁ := {σ | σ ∈ Icc a b ∧ tau p σ ≠ 0}) fun σ h => And.intro h.1.1 h.2
  have m : MapsTo (fun σ => ⌊2 * (σ - a)⌋₊) {σ | σ ∈ Icc a b ∧ tau p σ ≠ 0} (Finset.Iic ⌊2 * (b - a)⌋₊) :=
    fun σ h => Finset.mem_Iic.2 (Nat.floor_mono (by linarith [h.1.2]))
  have f := Finite.of_injOn m i (Finset.finite_toSet _)
  refine ⟨f.toFinset, ?_, by simp⟩
  rw [← f.coe_toFinset] at m i
  grw [Finset.card_le_card_of_injOn _ m i]
  simpa using Nat.floor_le (by linarith)

theorem summable_tau_mul (h : HasCompactSupport ψ) (p : P) : Summable fun σ => tau p σ * ψ σ := by
  obtain ⟨r, z, l⟩ := h.isCompact.isBounded.subset_closedBall_lt 0 0
  obtain ⟨T, -, m⟩ := exists_graphs p (neg_le_self z.le)
  exact summable_of_ne_finset_zero (s := T) fun σ k => by_contra fun e =>
    k ((m σ).2 ⟨abs_le.1 (by simpa using l (subset_tsupport _ (right_ne_zero_of_mul e))), left_ne_zero_of_mul e⟩)

theorem band_nonneg (h : ∀ σ, 0 ≤ ψ σ) (p : P) : 0 ≤ tauFunctional ψ p := tsum_nonneg fun σ => mul_nonneg (tau_nonneg p σ) (h σ)

theorem tauFunctional_mono (s : HasCompactSupport ψ) (t : HasCompactSupport χ) (h : ∀ σ, ψ σ ≤ χ σ) (p : P) : tauFunctional ψ p ≤ tauFunctional χ p :=
  (summable_tau_mul s p).tsum_le_tsum (fun σ => mul_le_mul_of_nonneg_left (h σ) (tau_nonneg p σ)) (summable_tau_mul t p)

theorem le_tauFunctional (s : HasCompactSupport ψ) (h : ∀ σ, 0 ≤ ψ σ) (p : P) (σ) : tau p σ * ψ σ ≤ tauFunctional ψ p :=
  (summable_tau_mul s p).le_tsum σ fun σ _ => mul_nonneg (tau_nonneg p σ) (h σ)

theorem band_eq_tau_mul_of_unique (h : ∀ s, tau p s ≠ 0 → ψ s ≠ 0 → s = σ) : tauFunctional ψ p = tau p σ * ψ σ :=
  tsum_eq_single σ fun s k => by_contra fun e => k (h s (left_ne_zero_of_mul e) (right_ne_zero_of_mul e))

theorem exists_tau_ne_zero_of_band_ne_zero (h : tauFunctional ψ p ≠ 0) : ∃ σ, tau p σ ≠ 0 ∧ ψ σ ≠ 0 := by
  contrapose! h; exact (tsum_congr fun σ => mul_eq_zero.2 (or_iff_not_imp_left.2 (h σ))).trans tsum_zero

theorem tauFunctional_le (l : a ≤ b) (z : 0 ≤ M) (h : ∀ σ, tau p σ ≠ 0 → ψ σ ≠ 0 → σ ∈ Icc a b ∧ tau p σ * ψ σ ≤ M) : tauFunctional ψ p ≤ (2 * (b - a) + 1) * M := by
  obtain ⟨T, c, m⟩ := exists_graphs p l
  have k (σ) (e : tau p σ * ψ σ ≠ 0) := h σ (left_ne_zero_of_mul e) (right_ne_zero_of_mul e)
  rw [tauFunctional, tsum_eq_sum (s := T) fun σ n => by_contra fun e => n ((m σ).2 ⟨(k σ e).1, left_ne_zero_of_mul e⟩)]
  grw [← c, ← nsmul_eq_mul]
  exact T.sum_le_card_nsmul _ _ fun σ _ => (eq_or_ne _ 0).elim (·.trans_le z) fun e => (k σ e).2

theorem band_flow_eq_band_comp_sub (t) (p : P) : tauFunctional ψ (flow t p) = tauFunctional (fun σ => ψ (σ - t)) p := by
  simp only [tauFunctional, tau_flow]; simpa using (Equiv.addRight t).tsum_eq fun σ => tau p σ * ψ (σ - t)

theorem z_eq_zero_of_band_ne_zero (h : tauFunctional ψ p ≠ 0) : z p = 0 ∧ z' p = 0 := let ⟨_, k, _⟩ := exists_tau_ne_zero_of_band_ne_zero h; isFinite_of_dwell k

variable (P) in
theorem exists_tau_le : ∃ C ≥ 0, ∀ (p : P) σ, tau p σ ≤ C * exp (C * |σ|) * majorant p := by
  have c := plateau_compact (a := 0) le_rfl one_pos
  obtain ⟨C, h⟩ := (dets P).exists_flatBand contDiff_plateau c
  have z : 0 ≤ C := let ⟨_, _, _, _, s, _⟩ := h 0; by simpa using s.nonneg
  refine ⟨C, z, fun p σ => ?_⟩
  obtain e | k := eq_or_ne (tau p σ) 0
  · have := majorant_pos p; rw [e]; positivity
  obtain ⟨H, _, -, -, s, -, e⟩ := h σ
  refine le_trans ?_ ((e p (isFinite_of_dwell k)).1.trans_le (s.le p))
  simpa [plateau_sub, plateau_eq_one, tauFunctional] using le_tauFunctional (plateau_compact (a := σ) le_rfl one_pos) (fun _ => plateau_nonneg le_rfl one_pos) p σ

theorem spot_eq (h : tau p σ ≠ 0) (l : |σ - α| < 1 / 4) : spot α p = σ := by
  have e : ∃ σ, |σ - α| < 1 / 4 ∧ tau p σ ≠ 0 := ⟨σ, l, h⟩
  rw [spot, dite_eq_left e]
  exact dwell_apart e.choose_spec.2 h (by linarith [e.choose_spec.1, abs_sub_le e.choose α σ, abs_sub_comm α σ])

theorem abs_spot_sub (α) (p : P) : |spot α p - α| < 1 / 4 := by
  unfold spot; split_ifs with h; exacts [h.choose_spec.1, by simp]

theorem spot_flow (t) (p : P) : spot α (flow t p) = spot (α + t) p - t := by
  by_cases h : ∃ σ, |σ - α| < 1 / 4 ∧ tau (flow t p) σ ≠ 0
  · obtain ⟨σ, l, h⟩ := h
    rw [spot_eq h l, spot_eq (tau_flow t p σ ▸ h) (by simpa using l), add_sub_cancel_right]
  rw [spot, dite_eq_right h, spot, dite_eq_right, add_sub_cancel_right]
  exact fun ⟨σ, l, k⟩ => h ⟨σ - t, by rwa [sub_sub, add_comm], by simpa [tau_flow] using k⟩

theorem strip_flow (t) (p : P) : strip ρ α (flow t p) = strip ρ (α + t) p := by
  simp only [strip, band_flow_eq_band_comp_sub, plateau_sub, sub_add_eq_add_sub, add_right_comm]

theorem flow_mem_near (t) : flow t p ∈ near ρ α ↔ p ∈ near ρ (α + t) :=
  (Equiv.addRight t).exists_congr fun σ => by simp [tau_flow]

theorem strip_nonneg (r : 0 < ρ) (p : P) : 0 ≤ strip ρ α p := band_nonneg (fun _ => plateau_nonneg (by linarith) r) p

theorem Base.abs_lt_of_plateau (r : 0 < ρ) (h : plateau (α - ρ) (α + ρ) ρ σ ≠ 0) : |σ - α| < 2 * ρ :=
  let ⟨a, b⟩ := plateau_ne_zero (by linarith) r h; abs_lt.2 ⟨by linarith, by linarith⟩

theorem strip_eq_mul (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (h : tau p σ ≠ 0) (l : |σ - α| ≤ 1 / 4) : strip ρ α p = tau p σ * plateau (α - ρ) (α + ρ) ρ σ :=
  band_eq_tau_mul_of_unique fun s k e => dwell_apart k h (by linarith [Base.abs_lt_of_plateau r e, abs_sub_le s α σ, abs_sub_comm α σ])

theorem strip_eq (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (h : tau p σ ≠ 0) (l : |σ - α| ≤ ρ) : strip ρ α p = tau p σ := by
  rw [strip_eq_mul r r' h (by linarith), plateau_eq_one r, mul_one] <;> linarith [abs_le.1 l]

theorem exists_of_strip (r : 0 < ρ) (r' : ρ ≤ 1 / 8) (h : strip ρ α p ≠ 0) : ∃ σ, |σ - α| < 2 * ρ ∧ tau p σ ≠ 0 ∧ strip ρ α p ≤ tau p σ := by
  obtain ⟨σ, k, e⟩ := exists_tau_ne_zero_of_band_ne_zero h
  have l := Base.abs_lt_of_plateau r e
  exact ⟨σ, l, k, (strip_eq_mul r r' k (by linarith)).trans_le (mul_le_of_le_one_right (tau_nonneg ..) plateau_le_one)⟩

theorem ceiling_nonneg (l : 0 ≤ L) (p : P) : 0 ≤ ceiling L p := band_nonneg (fun _ => plateau_nonneg (by linarith) one_pos) p

theorem baseUpperBound_nonneg (l : 0 ≤ L) (p : P) : 0 ≤ baseUpperBound L p := by unfold baseUpperBound; split_ifs; exacts [ceiling_nonneg l p, (majorant_pos p).le]

theorem roof_eq_ceiling_of_tau_ne_zero (h : tau p σ ≠ 0) : baseUpperBound L p = ceiling L p := ite_eq_left (z'_of_tau h)

theorem ceiling_le_baseUpperBound (p : P) : ceiling L p ≤ baseUpperBound L p := by
  unfold baseUpperBound; split_ifs with h
  exacts [le_rfl, (of_not_not fun k => h (z_eq_zero_of_band_ne_zero k).2 : ceiling L p = 0).trans_le (majorant_pos p).le]

theorem band_le_ceiling_of_support_bound (l : 0 ≤ L) (h : ∀ σ, ψ σ ≠ 0 → |σ| ≤ L ∧ ψ σ ≤ 1) (p : P) : tauFunctional ψ p ≤ ceiling L p := by
  refine tauFunctional_mono (.of_support_subset_isCompact isCompact_Icc fun σ k => abs_le.1 (h σ k).1) (plateau_compact (by linarith) one_pos) (fun σ => ?_) p
  obtain e | k := eq_or_ne (ψ σ) 0
  · exact e.trans_le (plateau_nonneg (by linarith) one_pos)
  exact (h σ k).2.trans (plateau_eq_one one_pos (abs_le.1 (h σ k).1).1 (abs_le.1 (h σ k).1).2).ge

theorem sum_tau_le_ceiling (l : 0 ≤ L) {T : Finset ℝ} (h : ∀ σ ∈ T, |σ| ≤ L) (p : P) : ∑ σ ∈ T, tau p σ ≤ ceiling L p := by
  refine le_of_eq_of_le (Finset.sum_congr rfl fun σ m => ?_) ((summable_tau_mul (plateau_compact (neg_le_self l) one_pos) p).sum_le_tsum T
    fun σ _ => mul_nonneg (tau_nonneg ..) (plateau_nonneg (neg_le_self l) one_pos))
  rw [plateau_eq_one one_pos (abs_le.1 (h σ m)).1 (abs_le.1 (h σ m)).2, mul_one]

theorem tau_le_ceiling (h : |σ| ≤ L) (p : P) : tau p σ ≤ ceiling L p := by
  simpa using sum_tau_le_ceiling ((abs_nonneg _).trans h) (T := {σ}) (by simpa) p

theorem strip_le_ceiling (r : 0 < ρ) (h : |α| + 2 * ρ ≤ L) (p : P) : strip ρ α p ≤ ceiling L p :=
  band_le_ceiling_of_support_bound (le_trans (by positivity) h) (fun σ k => ⟨by linarith [Base.abs_lt_of_plateau r k, abs_sub_abs_le_abs_sub σ α], plateau_le_one⟩) p

theorem ceiling_flow_le {t L'} (l : 0 ≤ L) (h : L + |t| ≤ L') (p : P) : ceiling L (flow t p) ≤ ceiling L' p := by
  have := abs_nonneg t; have := neg_abs_le t; have := le_abs_self t
  simp only [ceiling, band_flow_eq_band_comp_sub, plateau_sub]
  exact tauFunctional_mono (plateau_compact (by linarith) one_pos) (plateau_compact (by linarith) one_pos)
    (fun σ => sub_le_sub (smoothTransition.monotone (by linarith)) (smoothTransition.monotone (by linarith))) p

theorem ceiling_mono {L'} (l : 0 ≤ L) (h : L ≤ L') (p : P) : ceiling L p ≤ ceiling L' p := by
  simpa [flow_zero] using ceiling_flow_le (t := 0) l (by simpa) p

theorem baseUpperBound_mono {L'} (l : 0 ≤ L) (h : L ≤ L') (p : P) : baseUpperBound L p ≤ baseUpperBound L' p := by
  unfold baseUpperBound; split_ifs; exacts [ceiling_mono l h p, le_rfl]

theorem ceiling_le (l : 0 ≤ L) (z : 0 ≤ M) (h : ∀ s, |s| < L + 1 → tau p s ≠ 0 → tau p s ≤ M) : ceiling L p ≤ (4 * L + 5) * M := by
  refine (tauFunctional_le (a := -L - 1) (b := L + 1) (by linarith) z fun s k e => ?_).trans_eq (by ring)
  have m := plateau_ne_zero (neg_le_self l) one_pos e
  exact ⟨Ioo_subset_Icc_self m, (mul_le_of_le_one_right (tau_nonneg ..) plateau_le_one).trans (h s (abs_lt.2 ⟨by linarith [m.1], m.2⟩) k)⟩

theorem ceiling_le_of_deep (l : 0 ≤ L) (h : zs S p < tau p σ) (all : ∀ q : ℕ, q.Prime → 0 < zp q p → log q ≤ L + 1 + |σ| → q ∈ S) :
    ceiling L p ≤ (4 * L + 5) * tau p σ := by
  refine ceiling_le l (tau_nonneg ..) fun s m k => ?_
  obtain rfl | ne := eq_or_ne s σ
  · rfl
  obtain ⟨q, pr, o, d⟩ := exists_prime_of_tau ((setFibre_nonneg S p).trans_lt h).ne' k ne
  have := (primeFibre_le_setFibre (all q pr o (by linarith [abs_sub s σ])) p).trans_lt h
  exact (tau_le_of_branch pr o this ne).trans this.le

end GaussianTensorProducts
