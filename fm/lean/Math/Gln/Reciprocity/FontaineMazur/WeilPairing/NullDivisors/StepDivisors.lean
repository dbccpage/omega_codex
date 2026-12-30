import Gln.Reciprocity.FontaineMazur.WeilPairing.NullDivisors.Completion

open MeasureTheory Real Set Filter Topology

namespace FontaineMazurTheory.Weil

variable {a b c n ε C : ℝ} {ν D : ℝ → ℝ} {p : ℕ}

theorem VariationLE.fold_clamp (hD : VariationLE C D) (hs : HasCompactSupport D) (hp : 2 ≤ p) :
    VariationLE C fun u => fold p D (max 0 (min u (log p))) := by
  obtain ⟨s, hs⟩ := exists_finset_fold hs hp 0 (log p)
  obtain ⟨V, hV, dom⟩ := hD
  have mV : Monotone V := fun u v h => sub_nonneg.1 ((abs_nonneg _).trans (dom u v h))
  have pos := log_natCast_nonneg p
  have mem (u) : max 0 (min u (log p)) ∈ Icc 0 (log p) := by simp [pos]
  have tele {x} (hx : x ≤ log p) : ∀ k : ℤ, (∀ i ∈ s, i < k) →
      ∑ i ∈ s, (V (x + i * log p) - V (i * log p)) ≤ V (k * log p) := by
    refine Finset.induction_on_max s (fun k _ => (hV _).1) fun j s hj ih k hk => ?_
    have : (j : ℝ) + 1 ≤ k := mod_cast hk j (by simp)
    rw [Finset.sum_insert fun h => (hj j h).false]
    linarith [ih j hj, mV (show x + j * log p ≤ k * log p by nlinarith)]
  obtain ⟨k, hk⟩ := s.bddAbove
  refine ⟨fun u => ∑ i ∈ s, (V (max 0 (min u (log p)) + i * log p) - V (i * log p)),
    fun u => ⟨Finset.sum_nonneg fun i _ => sub_nonneg.2 (mV (by simp)),
      (tele (mem u).2 (k + 1) fun i hi => Int.lt_add_one_iff.2 (hk hi)).trans (hV _).2⟩, fun u v h => ?_⟩
  simp only [fold, tsum_eq_sum (hs _ (mem _)), ← Finset.sum_sub_distrib, sub_sub_sub_cancel_right]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => dom _ _ (by gcongr))

theorem RegularBy.fold_le_of_tail (hD : RegularBy C D) {R : ℝ} (hR : 0 ≤ R) (zero : ∀ u, |u| ≤ R → D u = 0)
    (hp : 2 ≤ p) (u : ℝ) : fold p D u ≤ 16 * C * exp (-(R / 2)) := by
  have hC := hD.nonneg
  have env (v) : |envelope v| ≤ 1 * envelope v := by simp [abs_of_pos (envelope_pos v)]
  have sum (v) := (summable_fold_of_le_envelope env hp v).hasSum
  have le (v) : ∑' i : ℤ, envelope (v + i * log p) ≤ 8 * 1 := le_of_abs_le (abs_fold_le_of_le_envelope env hp v)
  refine (hasSum_le (fun i => ?_) (hD.regular.summable_fold hp u).hasSum
    (((sum (u - R)).add (sum (u + R))).mul_left (C * exp (-(R / 2))))).trans (by grw [le, le]; linarith)
  rw [sub_add_eq_add_sub, add_right_comm u R]
  generalize u + i * log p = v
  rcases le_total |v| R with hv | hv
  · rw [zero v hv]; unfold envelope; positivity
  rw [mul_assoc]
  refine (le_of_abs_le (hD.abs_le v)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  simp only [envelope, mul_add, ← exp_add]
  clear * - hv hR
  rcases le_total 0 v with h | h
  · exact le_add_of_le_of_nonneg (exp_le_exp.2 (by grind)) (exp_nonneg _)
  · exact le_add_of_nonneg_of_le (exp_nonneg _) (exp_le_exp.2 (by grind))

private theorem exists_compact (hν : IsSmooth ν) (h0 : 0 ≤ ν) (hp : 2 ≤ p) (hc : ∀ u, fold p ν u = c) (hε : 0 < ε) :
    ∃ G, Regular G ∧ HasCompactSupport G ∧ 0 ≤ G ∧ (∀ u, fold p G u = c) ∧ (∀ u, |G u - ν u| ≤ ε) ∧
      weilNorm (G - ν) ≤ ε := by
  have reg := hν.regular
  obtain ⟨C, hC⟩ := id reg
  let g (n : ℕ) := fold p (ν - cutoff n ν)
  have eq (n u) : g n u = c - fold p (cutoff n ν) u := hc u ▸ fold_sub reg (reg.cutoff n) hp u
  have rest (n) : 0 ≤ ν - cutoff n ν := sub_nonneg.2 (cutoff_le h0 n)
  have g0 (n u) : 0 ≤ g n u := fold_nonneg (rest n) p u
  obtain ⟨e, lim, small⟩ : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ n u, g n u ≤ e n := by
    refine ⟨_, ?_, fun n => (hC.sub (hC.cutoff n)).fold_le_of_tail n.cast_nonneg
      (fun u hu => by simp [cutoff_of_abs_le hu]) hp⟩
    simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_div_const two_pos)).const_mul (16 * (C + 3 * C))
  have zero (n u) (hu : log p < |u|) : (block 0 (log p) * g n) u = 0 :=
    mul_eq_zero_of_left ((block_apply ..).trans (if_neg (by clear * - hu; grind))) _
  obtain ⟨B, hB⟩ : ∃ B, ∀ n, VariationLE B (block 0 (log p) * g n) := by
    obtain ⟨A, hA⟩ : ∃ A, ∀ n, VariationLE A (cutoff n ν) :=
      ⟨_, fun n => (variationLE_plateau one_pos _ _).mul hν.variationLE (abs_plateau_le _ _ _) hC.abs_le_const⟩
    have var (n) : VariationLE A fun u => g n (max 0 (min u (log p))) := by
      simpa only [eq, zero_add] using (VariationLE.const c).sub ((hA n).fold_clamp (hasCompactSupport_cutoff n ν) hp)
    refine ⟨_, fun n => ((VariationLE.block 0 (log p)).mul (var n) (a := 1)
      (fun v => by rw [block_apply]; split_ifs <;> simp) fun _ => (hC.sub (hC.cutoff n)).abs_fold_le hp _).congr
      (fun u => ?_) le_rfl⟩
    rw [Pi.mul_apply, block_apply]
    split_ifs with h
    · rw [min_eq_left h.2, max_eq_right h.1.le]
    · simp
  have hK (n) := RegularBy.of_variationLE (hB n) (log_natCast_nonneg p) (zero n)
  have conv := reg.converges_cutoff.add <| .of_ae (.of_forall hK) .zero <| .of_forall fun u => by
    simpa using (squeeze_zero (g0 · u) (small · u) lim).const_mul (block 0 (log p) u)
  rw [add_zero] at conv
  obtain ⟨n, h1, h2⟩ := ((lim.eventually_le_const hε).and (conv.3.eventually_le_const hε)).exists
  refine ⟨_, (reg.cutoff n).add (hK n).regular, (hasCompactSupport_cutoff n ν).add (hasCompactSupport_of_eq_zero (zero n)),
    add_nonneg (cutoff_nonneg h0 n) (mul_nonneg (block_nonneg _ _) (g0 n)), fun u => ?_, fun u => ?_, h2⟩
  · have := fold_block_mul (g := g n) (periodic_fold p _) hp 0 u
    rw [zero_add] at this
    rw [fold_add (reg.cutoff n) (hK n).regular hp, this, eq, add_sub_cancel]
  · have : ν u - cutoff n ν u ≤ g n u := le_fold (reg.sub (reg.cutoff n)) (rest n) hp u
    simp only [Pi.add_apply, Pi.mul_apply, block_apply, abs_le]
    split_ifs <;> constructor <;> linarith [small n u, cutoff_le h0 n u]

theorem IsSmooth.exists_step_fold_eq (hν : IsSmooth ν) (h0 : 0 ≤ ν) (hp : 2 ≤ p) (hc : ∀ u, fold p ν u = c)
    (hε : 0 < ε) : ∃ θ, IsStep θ ∧ 0 ≤ θ ∧ (∀ u, fold p θ u = c) ∧ (∀ u, |θ u - ν u| ≤ ε) ∧ weilNorm (θ - ν) ≤ ε := by
  obtain ⟨G, reg, supp, G0, hG, near, norm⟩ := exists_compact hν h0 hp hc (half_pos hε)
  obtain ⟨A, var⟩ := reg.exists_variationLE supp
  obtain ⟨R, hR, out⟩ := exists_eq_zero_of_hasCompactSupport supp
  obtain ⟨K, hK⟩ := hν.exists_lipschitzWith
  have logp : 0 < log p := log_pos (mod_cast hp)
  let h (m : ℕ) := log p / (m + 1)
  have pos (m) : 0 < h m := by positivity
  have lim : Tendsto h atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  obtain ⟨r, hr⟩ : ∃ r : ℕ → ℝ → ℝ, ∀ m u, r m u = ⌈u / h m⌉ * h m := ⟨_, fun _ _ => rfl⟩
  have mono (m) : Monotone (r m) := fun u v _ => by have := pos m; rw [hr, hr]; gcongr
  have close (m u) : |r m u - u| ≤ h m := by
    have h1 := (div_le_iff₀ (pos m)).1 (Int.le_ceil (u / h m))
    have h2 := (lt_div_iff₀ (pos m)).1 (sub_lt_iff_lt_add.2 (Int.ceil_lt_add_one (u / h m)))
    rw [hr, abs_le]; constructor <;> linarith
  have zero (m u) (hu : R + log p < |u|) : G (r m u) = 0 := out _ <| by
    have : h m ≤ log p := div_le_self logp.le (by simp)
    linarith [close m u, abs_sub_abs_le_abs_sub u (r m u), abs_sub_comm u (r m u)]
  have conv : Converges (fun m u => G (r m u)) atTop G :=
    .of_ae (.of_forall fun m => .of_variationLE (var.comp_monotone (mono m)) (by positivity) (zero m)) reg
      (reg.ae_continuousAt.mono fun u hu =>
        hu.tendsto.comp (tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm (close · u) lim)))
  obtain ⟨m, h1, h2⟩ := (((lim.const_mul (K : ℝ)).eventually_le_const (u := ε / 2) (by simpa)).and
    (conv.3.eventually_le_const (half_pos hε))).exists
  have step : IsStep fun u => G (r m u) :=
    .of_grid (pos m) (hasCompactSupport_of_eq_zero (zero m)) fun u v e => by simp only [hr, e]
  refine ⟨_, step, fun u => G0 (r m u), fun u => (tsum_congr fun i => congrArg G ?_).trans (hG (r m u)), fun u => ?_,
    by linarith [weilNorm_sub_le step.regular reg hν.regular]⟩
  · have : i * log p = (i * (m + 1) : ℤ) * h m := by simp only [h]; push_cast; field_simp
    rw [hr, hr, this, add_div, mul_div_cancel_right₀ _ (pos m).ne', Int.ceil_add_intCast, Int.cast_add, add_mul]
  · have : |ν (r m u) - ν u| ≤ K * h m := hK.dist_le_mul_of_le (close m u)
    linarith [near (r m u), abs_sub_le (G (r m u)) (ν (r m u)) (ν u)]

theorem IsBalancedDivisor.exists_step (hν : IsBalancedDivisor ν) (hε : 0 < ε) :
    ∃ θ, IsStep θ ∧ 0 ≤ θ ∧ (∀ u, fold 2 θ u = deg ν / log 2) ∧ (∀ u, |θ u - ν u| ≤ ε) ∧
      weilNorm (θ - ν) ≤ ε ∧ |wt θ - wt ν| ≤ ε ∧ Q θ ≤ ε := by
  obtain ⟨θ, step, h0, hc, near, norm⟩ := hν.smooth.exists_step_fold_eq hν.nonneg le_rfl hν.fold_eq (lt_min hε one_pos)
  simp only [le_min_iff] at near norm
  refine ⟨θ, step, h0, hc, fun u => (near u).1, norm.1,
    wt_sub step.regular hν.regular ▸ (abs_wt_le_weilNorm _).trans norm.1, ?_⟩
  rw [← sub_add_cancel θ ν, hν.isNull.Q_add_right (step.regular.sub hν.regular)]
  nlinarith [Q_le_weilNorm_sq (θ - ν), weilNorm_nonneg (θ - ν), norm.1, norm.2]

theorem exists_step_ge_on (h : b - a < log 2) (hc : 0 < c) (hn : n < c) (hε : 0 < ε) :
    ∃ θ, IsStep θ ∧ 0 ≤ θ ∧ (∀ u, fold 2 θ u = c) ∧ (∀ u ∈ Icc a b, n ≤ θ u) ∧ Q θ ≤ ε := by
  obtain ⟨m, hm, hm'⟩ := exists_between hn
  obtain ⟨ν, hν, d, ge⟩ := exists_balanced_ge_on h ((div_lt_one hc).2 hm')
  obtain ⟨θ, step, h0, fold, near, -, -, small⟩ := (hν.smul hc.le).exists_step (lt_min hε (sub_pos.2 hm))
  refine ⟨θ, step, h0, fun u => ?_, fun u hu => ?_, small.trans (min_le_left ..)⟩
  · rw [fold, deg_smul, d, mul_div_cancel_right₀ _ (by positivity)]
  · have : |θ u - c * ν u| ≤ m - n := (near u).trans (min_le_right ..)
    linarith [(abs_le.1 this).1, (div_le_iff₀ hc).1 (ge u hu)]

end FontaineMazurTheory.Weil
