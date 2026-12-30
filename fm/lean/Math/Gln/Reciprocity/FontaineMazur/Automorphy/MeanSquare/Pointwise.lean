import Gln.Reciprocity.FontaineMazur.Automorphy.MeanSquare.WhittakerSupport
import Gln.Reciprocity.FontaineMazur.Automorphy.Poles.Places

noncomputable section

open NumberField Filter Real Matrix
open FontaineMazurTheory.Automorphy.Hecke hiding degree_mul degree_dual degree_one degree_levi
open AutomorphicRepresentationsGL (dK)
open scoped Classical

namespace FontaineMazurTheory.Automorphy.MeanSquare

variable {K : Type} [Field K] [NumberField K] {n d N M m : ℕ} {X E : ℝ} {w W W' : G K n → ℂ} {e : Place K →₀ ℕ} {g h r : G K n}
  {a : Place K → Fin d → ℂ}

def low (N M : ℕ) (x : ℝ) : Set (G K n) := {g | ∑ v ∈ Poles.above K M with ¬Divides v N, detOrder v g * log (RamanujanSelberg.q v) ≤ x}

theorem mul_mem_low (zero : ∀ v ∈ Poles.above K M, ¬Divides v N → detOrder v r = 0) : g * r ∈ low N M X ↔ g ∈ low N M X := by
  simp only [low, Set.mem_setOf_eq]
  rw [Finset.sum_congr rfl fun v hv => by rw [detOrder_mul, (Finset.mem_filter.1 hv).elim (zero v), add_zero]]

theorem upper_mul_mem_low (x) : upper x * g ∈ low N M X ↔ g ∈ low N M X := by simp [low, detOrder_mul, detOrder_upper]

theorem InCell.mem_low (cell : InCell N e g) (zero : ∀ v, Divides v N → e v = 0) :
    g ∈ low N M X ↔ ∑ v ∈ Poles.above K M, e v * log (RamanujanSelberg.q v) ≤ X := by
  rw [low, Set.mem_setOf_eq, Finset.sum_filter]
  refine iff_of_eq (congrArg (· ≤ X) (Finset.sum_congr rfl fun v _ => ?_))
  by_cases hv : Divides v N <;> simp [hv, zero, cell.detOrder_eq]

theorem isWhittaker_indicator {S : Set (G K n)} (hW : IsWhittaker W) (hS : ∀ x g, upper x * g ∈ S ↔ g ∈ S) :
    IsWhittaker (S.indicator W) := fun x g => by
  by_cases h : g ∈ S <;> simp [h, hS, hW x]

private theorem oscillation_indicator {S : Set (G K n)} (osc : HasOscillation N m E W) (hS : ∀ u ∈ near K n N, ∀ g, g * u ∈ S ↔ g ∈ S) :
    HasOscillation N m E (S.indicator W) := by
  induction m generalizing E W with
  | zero => exact fun g => (norm_indicator_le_norm_self ..).trans (osc g)
  | succ m ih =>
    exact ⟨fun g => (norm_indicator_le_norm_self ..).trans (osc.1 g), fun u hu =>
      (ih (osc.2 u hu)).congr (fun g => by by_cases h : g ∈ S <;> simp [h, hS u hu]) le_rfl⟩

theorem series_congr (eq : ∀ g, degree g = degree h → W g = W' g) (u) : series W u h = series W' u h :=
  tsum_congr fun γ => by rw [eq _ (by simp)]

theorem degreeGE_seed (seed : IsSeed N m w) (le : ∀ g ∈ ball K n N, |degree g| ≤ E) : DegreeGE (-E) w := fun g hg =>
  let ⟨x, hx⟩ := seed.support g hg
  by simpa using (abs_le.1 (le _ hx)).1

variable {p : ℕ → ℕ} {P : ℕ} (ha : ∀ v i, ‖a v i‖ ≤ 1) (hp : ∀ N, 0 < p N)
  (small : ∀ l ∈ Finset.Icc 1 P, SmallOperators (fun N => off (N * p N) a) l)
include ha hp small

theorem exists_major : ∃ c₀ : ℕ, ∀ n > P, ∃ k : ℝ, ∀ c : ℕ, ∀ᶠ m in atTop, ∀ᶠ M : ℕ in divisible, ∀ N (w : G K n → ℂ) x,
    IsSeed N m w → n + 2 ≤ N → N ∣ M → k * log N ≤ log M → c₀ * log M ≤ x → (P + 1) * x ≤ c * log M →
    ∀ h u, degree h ≤ P * x → ¬SlopesLE (5 * x) h → VectorLE M M u →
      ‖series ((low N (M * p M) x).indicator (lower (off N a) w)) u h‖ ≤ 2 := by
  obtain ⟨c₁, main⟩ := exists_norm_lower_le (fun N => norm_off_le ha _) (fun N => (omits_off _ a).of_dvd (dvd_mul_right ..)) small
  obtain ⟨c₀, hc₀⟩ := exists_nat_ge (max c₁ 1)
  rw [max_le_iff] at hc₀
  refine ⟨c₀, fun n hn => ?_⟩
  obtain ⟨cd, hcd⟩ := exists_abs_degree_ball_le K n
  obtain ⟨Cw, wide⟩ := exists_isWide K n d
  obtain ⟨_, -, mass⟩ := exists_hasMass_truncated K n d
  refine ⟨max cd (2 * n * (3 * dK K)), fun c => ?_⟩
  obtain ⟨C, osc, hC⟩ := ((eventually_oscillation_series K n (Cw * c)).and (eventually_ge_atTop c)).exists
  filter_upwards [main n hn C, eventually_gt_atTop 0] with m main m0
  filter_upwards [main, divisible_le_atTop (osc m), divisible_le_atTop (eventually_wave_eq_mul_dual K n), eventually_ge_nat 1,
    Geometry.eventually_le_log 1] with M main osc fixed pos L1 N w x seed hN dvd hk lo hi h u deg unstable₂ hu
  rw [max_mul_of_nonneg _ _ (log_natCast_nonneg N), max_le_iff] at hk
  have Lx : log M ≤ x := by nlinarith [hc₀.2]
  have X1 : 1 ≤ c * log M := by linarith [mul_nonneg P.cast_nonneg (show 0 ≤ x by linarith)]
  have degs (g) (hg : g ∈ ball K n N) : |degree g| ≤ x := (hcd N (by omega) g hg).trans (hk.1.trans Lx)
  have ge := degreeGE_seed seed degs
  have depth : degree h ≤ -x + c * log M := by linarith
  have above {v : Place K} := Poles.mem_above (v := v) (Nat.mul_pos pos (hp M))
  let a₀ (v : Place K) := if Divides v (M * p M) then off N a v else 0
  have om : Omits N a₀ := fun v hv => by simp [a₀, off, hv]
  have split : lower (off N a) w = lower (off (M * p M) a) (lower a₀ w) := by
    rw [lower_lower (fun v => by by_cases hv : Divides v (M * p M) <;> simp [a₀, off, hv])
      ((omits_off _ a).of_dvd (dvd.mul_right _)) om ge (isSpherical_of_oscillation seed.2 m0)]
    congr 1; funext v
    by_cases hv : Divides v (M * p M)
    · simp [a₀, off, hv]
    · simp [a₀, off, hv, mt (divides_of_dvd · (dvd.mul_right _)) hv]
  have wide := wide N m w a₀ seed m0 om (fun v i => by simp only [a₀]; split_ifs <;> simp [norm_off_le ha]) _ X1
  set w₀ := (low N (M * p M) x).indicator (act (truncated n a₀ (c * log M)) w) with hw₀
  have wide : IsWide M m ((Cw * c : ℕ) * log M) w₀ := IsWide.mono ⟨isWhittaker_indicator wide.1 fun _ _ => upper_mul_mem_low _,
    oscillation_indicator wide.2 fun u hu g => mul_mem_low fun v _ hv => detOrder_of_mem (mem_unitsOff_of_hasLevel hu.1 v hv),
    fun g hg => wide.3 g (Set.indicator_apply_ne_zero.1 hg).2⟩ dvd pos (by push_cast; linarith)
  have supp (g) (hg : series w₀ u g ≠ 0) : -x ≤ degree g ∧ SlopesGE (-(3 * dK K * log N)) g ∧ degree g ≤ 2 * x := by
    obtain ⟨γ, ne⟩ : ∃ γ, w₀ (rat K γ * g) ≠ 0 := by
      by_contra! k; exact hg (by simp only [series, k, zero_mul, tsum_zero])
    obtain ⟨mem, ne⟩ := Set.indicator_apply_ne_zero.1 ne
    obtain ⟨e, -, zero, cell⟩ := exists_inCell seed ne
    have norm : logNorm e ≤ x := (e.sum_of_support_subset (fun v hv => above.2 (by_contra fun k =>
      Finsupp.mem_support_iff.1 hv (zero v (if_neg k)))) _ (by simp)).trans_le ((cell.mem_low fun v hv => zero v (om v hv)).1 mem)
    have := abs_le.1 (cell.abs_degree_le degs)
    rw [degree_mul, degree_rat] at this
    exact ⟨by linarith [this.1, logNorm_nonneg e], (slopesGE_rat_mul γ).1 (cell.slopesGE (by omega)), by linarith [this.2]⟩
  refine le_of_eq_of_le (congrArg norm ?_) (main (series w₀ u) _ x (wide.1.isAutomorphic_series u) (osc _ u wide hu) (by positivity)
    (by linarith [hk.2]) (by grw [hc₀.1, lo]) (by grw [hi, hC]) (fun g hg => (supp g hg).2) h deg unstable₂)
  obtain ⟨ι, _, z, r, hr, eq⟩ := exists_sum_of_hasMass (mass _ _ (omits_off (M * p M) a) (norm_off_le ha _) _ X1)
  rw [lower_eq_act (fun g hg => (supp g hg).1) _ depth, ← truncated, eq]
  simp only [series, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum fun i _ => (wide.compact m0 pos).summable (h * r i) fun γ k => by rw [k, zero_mul, mul_zero]]
  refine tsum_congr fun γ => ?_
  have depth : degree (rat K γ.out⁻¹ * h) ≤ -x + c * log M := by rwa [degree_mul, degree_rat, zero_add]
  simp only [← mul_assoc _ h]
  generalize rat K γ.out⁻¹ * h = g at depth
  have term (i) : w₀ (g * r i) * psi K (lastRow (g * r i) ⬝ᵥ u) =
      (if g ∈ low N (M * p M) x then lower a₀ w (g * r i) else 0) * psi K (lastRow g ⬝ᵥ u) := by
    obtain ⟨s, ⟨away, int, s0⟩, e⟩ := hr i
    rw [← e]
    trans w₀ (g * dual s) * lastRowCharacter u g
    · exact mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun ne => (fixed g s u (wide.row _ ne) hu
        ⟨away.1, fun v hv => away.2.1 v (divides_of_dvd hv (dvd_mul_right ..)), away.2.2⟩ int).symm)
    rw [lower_eq_act (x := c * log M) ge _ (by rw [degree_mul, degree_dual]; linarith), hw₀, Set.indicator_apply]
    exact congrArg (· * _) (if_congr (mul_mem_low fun v hv _ =>
      detOrder_of_mem ((dual_mem_away away).2.1 v (above.1 hv) ▸ one_mem _)) rfl rfl)
  rw [Set.indicator_apply, split, lower_eq_act (ge.lower a₀) _ depth, ← truncated, eq]
  simp only [term]
  split_ifs <;> simp [Finset.sum_mul, mul_assoc]

theorem eventually_pointwise : ∀ᶠ c₁ : ℕ in atTop, ∃ n > 0, ∀ᶠ k : ℕ in atTop, ∃ m > 0, ∀ᶠ N : ℕ in divisible,
    ∀ N₁ (w : G K n → ℂ), IsSeed N₁ m w → n + 2 ≤ N₁ → N₁ ∣ N → ∀ h y, degree h ≤ P * (c₁ * (k * log N)) →
      ¬SlopesLE (5 * (c₁ * (k * log N))) h → ‖series (lower (off N₁ a) w) ((h⁻¹).val *ᵥ y) h‖ ≤ 2 ∨ ∃ D ∈ Finset.Icc 1 (N ^ k),
        ‖series ((low N₁ (D * N ^ k * p (D * N ^ k)) (c₁ * (k * log N))).indicator (lower (off N₁ a) w)) ((h⁻¹).val *ᵥ y) h‖ ≤ 2 := by
  obtain ⟨c₀, major⟩ := exists_major ha hp small
  filter_upwards [eventually_ge_atTop (2 * c₀)] with c₁ hc₁
  obtain ⟨n, hn, big⟩ := ((eventually_gt_atTop P).and (eventually_ge_atTop (4 * P * c₁))).exists
  obtain ⟨k₀, major⟩ := major n hn
  obtain ⟨C, arcs⟩ := exists_minor_or_major K n
  obtain ⟨cd, hcd⟩ := exists_abs_degree_ball_le K n
  obtain ⟨Cw, wide⟩ := exists_isWide K n d
  refine ⟨n, by omega, ?_⟩
  filter_upwards [eventually_gt_atTop (2 * C), tendsto_natCast_atTop_atTop.eventually_ge_atTop k₀] with k hC hk
  obtain ⟨m, m0, major, minor⟩ := ((eventually_gt_atTop 0).and ((major ((P + 1) * c₁)).and
    (eventually_minor K n (Cw * (P * c₁ * k + cd + 1))))).exists
  refine ⟨m, m0, ?_⟩
  filter_upwards [eventually_multiples major, divisible_le_atTop minor, arcs, eventually_ge_nat 2, Geometry.eventually_le_log 1]
    with N major minor arcs two L1 N₁ w seed hN dvd h y deg unstable₂
  have pos : 0 < N := by omega
  have Λ0 : 0 ≤ k * log N := by positivity
  rcases arcs h y (k * log N / 4) (by positivity) (by
    linarith [mul_le_mul_of_nonneg_right (show (4 * P * c₁ : ℝ) ≤ n from mod_cast big) Λ0]) with mi | ⟨D, D0, le, ξ, hu⟩
  · have ge := degreeGE_seed seed fun g hg => hcd N two g (ball_mono dvd pos hg)
    refine .inl (le_of_eq_of_le (congrArg norm (series_congr (fun g hg => ?_) _)) ((minor _ h y
      ((wide N₁ m w _ seed m0 (omits_off N₁ a) (norm_off_le ha _) ((P * c₁ * k + cd + 1 : ℕ) * log N)
      (one_le_mul_of_one_le_of_one_le (mod_cast Nat.succ_pos _) L1)).mono dvd pos (by push_cast; linarith)) mi).trans one_le_two))
    exact lower_eq_act ge _ (by push_cast; linarith)
  have hR : exp (2 * (k * log N / 4) + C * log N) ≤ (N ^ k : ℕ) := by
    rw [← le_log_iff_exp_le (by positivity), Nat.cast_pow, log_pow]
    nlinarith [show (2 * C : ℝ) < k from mod_cast hC]
  have logD : log D ≤ k * log N := by simpa using log_le_log (by positivity) (le.trans hR)
  have logM : log (D * N ^ k : ℕ) = log D + k * log N := by push_cast; rw [log_mul (by positivity) (by positivity), log_pow]
  have dvd' : N ∣ D * N ^ k := (dvd_pow_self N (by omega)).mul_left D
  refine .inr ⟨D, Finset.mem_Icc.2 ⟨D0, mod_cast le.trans hR⟩, ?_⟩
  rw [← series_add_rat _ _ _ ξ, ← mulVec_add]
  refine major _ (by positivity) dvd' N₁ w _ seed hN (dvd.trans dvd') ?_ ?_ ?_ h _ deg unstable₂
    (hu.mono (dvd_mul_right ..) (hR.trans (mod_cast Nat.le_mul_of_pos_left _ D0))) <;> rw [logM]
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    gcongr
    exacts [mod_cast (by omega), Nat.le_of_dvd pos dvd]
  · grw [logD, ← hc₁]; push_cast; linarith
  · grw [← log_natCast_nonneg D]; push_cast; linarith

end FontaineMazurTheory.Automorphy.MeanSquare
