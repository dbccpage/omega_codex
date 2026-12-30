import Gln.GaussianModel.AllRanks.Ball.Main
noncomputable section
namespace FormsAsCovers.Blur.Curves
open Grand Grand.Ball Set Filter Topology MeasureTheory CompactlySupportedFunctions
open scoped Pointwise
variable {X : Type} [Space X] {K : Set (Ball.V X)} {f r s t τ : ℝ}

theorem integral_of_sparse {μ : Measure (Ball.V X)} (z : μ (K \ {0}) = 0) {g : Ball.V X → ℝ} (k : ∀ u, g u ≠ 0 → u ∈ K) : ∫ u, g u ∂μ = μ.real {0} * g 0 := by
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := {0}), integral_singleton, smul_eq_mul]
  exact (measure_eq_zero_iff_ae_notMem.1 z).mono fun u a b => by_contra fun c => a ⟨k u c, b⟩

theorem atom_eq (k : ∀ u, gauge (Space.n X) u ≠ 0 → u ∈ K) (l : s ≤ t) (z : shell X s t (K \ {0}) = 0) : (shell X s t).real {0} * Ball.gauge (Space.n X) 0 = t - s := by
  rw [← integral_of_sparse z k, shell_eq l, (good_rad l).integral_eq, ← len_def, len_sub, time_rad, time_rad]

theorem between_eq_zero {n} (γ : Ball.Graph n) {Z} (m : MeasurableSet Z) (p : 0 < s) (l : s < t) : between γ.μ s t Z = 0 ↔ γ.m (Prod.snd ⁻¹' Z) = 0 := by
  have := γ.haar.finite
  have e {Z} (m : MeasurableSet Z) (t) : γ.μ t Z = ∫⁻ z in Prod.snd ⁻¹' Z, .ofReal (gaussianDensity t z.1) ∂γ.m := by
    rw [Ball.Graph.μ, Measure.map_apply measurable_snd m, withDensity_apply _ (measurable_snd m)]
  have k {Z} (m : MeasurableSet Z) : Measurable (γ.μ · Z) := by simp only [e m]; exact Measurable.lintegral_prod_right (by unfold gaussianDensity; fun_prop)
  have z (r) (i : r ∈ Ioc s t) : γ.μ r Z = 0 ↔ γ.m (Prod.snd ⁻¹' Z) = 0 := by
    have := p.trans i.1
    have pos (x : Euc (Fin γ.ℓ)) : ¬gaussianDensity r x ≤ 0 := not_le.2 (by unfold gaussianDensity; positivity)
    rw [e m, lintegral_eq_zero_iff (by unfold gaussianDensity; fun_prop)]; simp [EventuallyEq, pos]
  rw [between, Measure.bind_apply m (Measure.measurable_of_measurable_coe _ fun _ => k).aemeasurable, lintegral_eq_zero_iff (k m)]
  exact (eventually_congr ((ae_restrict_mem measurableSet_Ioc).mono z)).trans (@eventually_const _ _ (ae_restrict_neBot.2 (by simpa)) _)

theorem exists_level_of_sparse (c : IsCompact K) (k : ∀ u, Ball.gauge (Space.n X) u ≠ 0 → u ∈ K) (o : (interior K \ {0}).Nonempty)
    (z : ∀ s, shell X s r (K \ {0}) = 0) : ∃ e : Idem X, level e = r := by
  by_contra h
  obtain ⟨γ, τ, mono, im, act, e⟩ := (radii X).gap h
  obtain ⟨t, (p : 0 < t), rfl⟩ := im.ge (show Disjoint (uIcc r r) _ by rw [uIcc_self]; exact disjoint_singleton_left.2 h)
  change ∀ s > 0, ∀ t > 0, shell X _ _ = _ at e
  have m := c.measurableSet.diff (measurableSet_singleton 0)
  have null := (between_eq_zero γ m (half_pos p) (half_lt_self p)).1 (e _ (half_pos p) _ p ▸ z _)
  have all {s t} (p : 0 < s) (l : s < t) : shell X (τ s) (τ t) (K \ {0}) = 0 := by rwa [e _ p _ (p.trans l), between_eq_zero γ m p l]
  have atom {s : ℝ} (p : 0 < s) := atom_eq k (mono p (show 0 < 4 * s by positivity) (by linarith)).le (all p (by linarith))
  have step {s} (p : 0 < s) : τ (4 * (4 * s)) - τ (4 * s) = τ (4 * s) - τ s := by
    have g := congrArg (·.real {0}) ((radii X).green_act (.mk0 2 two_ne_zero) (τ s) (τ (4 * s)))
    simp only [act _ _ p, act _ (4 * s) (by positivity)] at g
    rw [map_measureReal_apply (continuous_const_smul _).measurable (measurableSet_singleton 0)] at g
    norm_num [preimage] at g
    rw [← atom p, ← atom (by positivity)]; exact congrArg (· * _) g.symm
  have steps (j : ℕ) : τ (4 * (4 ^ j * t)) - τ (4 ^ j * t) = τ (4 * t) - τ t ∧ τ (4 ^ j * t) = τ t + j • (τ (4 * t) - τ t) := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', mul_assoc, step (by positivity), succ_nsmul]; exact ⟨ih.1, by linarith⟩
  obtain ⟨s, d⟩ := shell_dense (isOpen_interior.sdiff isClosed_singleton) o (τ t)
  have pos := sub_pos.2 (mono p (show 0 < 4 * t by positivity) (by linarith))
  obtain ⟨j, l⟩ := exists_lt_nsmul pos (s - τ t)
  have a := all p (show t < 4 * (4 ^ j * t) by nlinarith [one_le_pow₀ (a := (4 : ℝ)) (n := j) (by norm_num)])
  have b : shell X _ _ + shell X _ _ = shell X _ _ := (radii X).green_add (r := τ t) (s := s) (t := τ (4 * (4 ^ j * t)))
    (le_of_not_ge fun l => d (by simp [shell_zero l])) (by linarith [steps j])
  rw [← b, Measure.add_apply, add_eq_zero] at a
  exact d (measure_mono_null (sdiff_subset_sdiff_left interior_subset) a.1)

variable (X) in
structure Disc (K : Set (Ball.V X)) (f τ : ℝ) where
  e : X
  r : ℝ
  ball : IsBall e
  rad_eq : rad X r = dirac e
  le : r ≤ f
  pos : 0 < τ
  value (ψ : CompactlySupportedFunctions _) (u) : (∀ v, ψ (u + v) ≠ 0 → v ∈ K) → P (rad X r - rad X f) ψ (tor u) = τ * ψ u
  period {s u} : τ ≤ (shell X s f).real {0} → (∀ a b, s ≤ a → (shell X a b).map (u + ·) = shell X a b) → tor u + e = e

theorem exists_disc (c : IsCompact K) (k : ∀ u, Ball.gauge (Space.n X) u ≠ 0 → u ∈ K) (o : (interior K \ {0}).Nonempty) (z : ∀ s, shell X s f (K \ {0}) = 0)
    (p : 0 < τ) : Nonempty (Disc X K f τ) := by
  have g := Ball.gauge_pos (Space.n X)
  obtain ⟨r, e⟩ : ∃ r, f - r = τ * Ball.gauge (Space.n X) 0 := ⟨_, sub_sub_cancel ..⟩
  have l : r ≤ f := by nlinarith
  obtain ⟨d, h⟩ := exists_level_of_sparse (r := r) c k o fun s => (le_total r s).elim (by simp [shell_zero ·]) fun h =>
    (add_eq_zero.1 ((congrArg (· (K \ {0})) ((radii X).green_add h l)).trans (z s))).1
  refine ⟨d.1, r, d.2, rad_level h, l, p, fun ψ u m => ?_, fun {s u} a b => eq_of_forall fun χ => ?_⟩
  · rw [(good_rad l).P_tor, ← shell_eq l, integral_of_sparse (z r) m, mul_right_cancel₀ g.ne' ((atom_eq k l (z r)).trans e), add_zero]
  have sf : s ≤ f := le_of_not_ge fun l => p.not_ge (by simpa [shell_zero l] using a)
  have sr : s ≤ r := by nlinarith [atom_eq k sf (z s)]
  simpa [rad_level h] using tendsto_nhds_unique_of_eventuallyEq ((rad_top (T (tor u) χ)).const_sub (rad X r (T (tor u) χ))) ((rad_top χ).const_sub (rad X r χ)) <|
    (eventually_ge_atTop r).mono fun t l => by simpa [conv_apply] using congrArg (· χ) ((good_rad l).mul_eq (shell_eq (X := X) l ▸ b r t sr))

theorem Δ_eq {h : C(X, ℝ)} (d : h ∈ Space.L.D) : Space.L.Δ h = Δ h := (isPot_laplacian_of_mem_domain d).eq.symm

theorem avg_tr_apply (a) (φ : CompactlySupportedFunctions _) (h : C(X, ℝ)) : avg (tr a φ) h = ∫ u, φ u * h (tor (a + u)) := by
  simp [avg_tr, conv_apply, avg_apply]

def bumpMean (f : ℝ) (φ : CompactlySupportedFunctions (Space.n X)) (a : Ball.V X) : Meas X := avg (tr a φ) ⊚ rad X f

theorem bumpMean_pos {φ : CompactlySupportedFunctions (Space.n X)} (p : φ.Nonneg) (f a) : Pos (bumpMean f φ a) := (CompactlySupportedFunctions.Nonneg.avg (φ := tr a φ) fun _ => p _).mul (isRad_rad f).pos

theorem bumpMean_near {φ ψ : CompactlySupportedFunctions (Space.n X)} (l : ∀ u, ψ u ≤ φ u) (f a) (h : C(X, ℝ)) : |bumpMean f φ a h - bumpMean f ψ a h| ≤ ((∫ u, φ u) - ∫ u, ψ u) * ‖h‖ := by
  have e : bumpMean f (φ - ψ) a = bumpMean f φ a - bumpMean f ψ a := by simp only [bumpMean, show tr a (φ - ψ) = tr a φ - tr a ψ from rfl, map_sub, diff_mul]
  have := ContinuousLinearMap.le_of_opNorm_le _ (bumpMean_pos (φ := φ - ψ) (fun u => sub_nonneg.2 (l u)) f a).norm_le h
  rw [e] at this
  exact this.trans_eq (by simp [bumpMean, (isRad_rad f).one, avg_tr_apply])

theorem bumpMean_sub {φ : CompactlySupportedFunctions (Space.n X)} {H : ℝ} (l : ∀ t w, (∫ u, φ.cor φ u ∂shell X f t) - ∫ u, φ.cor φ (w + u) ∂shell X f t ≤ H) {h : C(X, ℝ)}
    (m : h ∈ Space.L.D) (a) : (bumpMean f φ a h - bumpMean f φ 0 h) ^ 2 ≤ Space.L.Δ h h * (4 * H) := by
  have d := (isPot_laplacian_of_mem_domain m).mem
  have zero : tr 0 φ = φ := by ext; simp
  have tra (g : C(X, ℝ)) : avg (tr a φ - φ) g = conv (avg φ) g (tor a) - conv (avg φ) g 0 := by simp [avg_tr]
  generalize e : tr a φ - φ = ψ at tra
  have key (t) (le : f ≤ t) : (rad X f - rad X t) (conv (avg ψ) h) ^ 2 ≤ Δ h h * (4 * H) := by
    have g := good_rad (X := X) le
    have two : ‖rad X f - rad X t‖ ≤ 1 + 1 := norm_sub_le_of_le (isRad_rad f).norm_le (isRad_rad t).norm_le
    replace l := l t
    simp only [shell_eq le, ← g.P_tor, g.integral_eq] at l
    generalize rad X f - rad X t = σ at *
    have sq (ψ : CompactlySupportedFunctions _) : P σ (cor ψ ψ) = conv (avg ψ) (P σ ψ) := by
      rw [P_def, avg_cor, mul_swap (avg ψ), mul_mul, (potential_mul_eq_conv_rev _ (g.linked ψ)).2, rev_rev]; rfl
    have pair {h} (d : h ∈ D X) : Δ h (P σ ψ) = σ (conv (avg ψ) h) := (laplacian_apply_potential (g.linked ψ) d).trans (by rw [mul_swap]; rfl)
    have p : P σ ψ ∈ D X := potential_mem_domain (g.linked ψ)
    have small : P σ (cor ψ ψ) 0 ≤ 2 * H := by
      have l₁ := l a; have l₂ := l (-a)
      rw [sq, conv_zero, tra, ← e, map_sub, P_tr g.linked, map_sub, ← T_conv, ← sq]
      simp only [ContinuousMap.sub_apply, T_apply, ← map_add, neg_add_cancel, map_zero, add_zero]; linarith
    have energy : Δ (P σ ψ) (P σ ψ) ≤ 4 * H := by
      have b := (g.norm_cor ψ).trans small
      rw [pair p, ← sq]; nlinarith [(le_abs_self _).trans (abs_apply_le σ b), (norm_nonneg _).trans b]
    rw [← pair d]
    exact (sq_le_of_symm Δ_nonneg d p (Δ_symm d p)).trans (mul_le_mul_of_nonneg_left energy (Δ_nonneg d))
  have := le_of_tendsto (((rad_top (conv (avg ψ) h)).const_sub (rad X f (conv (avg ψ) h))).pow 2) ((eventually_ge_atTop f).mono key)
  rw [dirac_apply, conv_far, tra 1, conv_swap, ← e] at this
  simpa [Δ_eq m, bumpMean, zero] using this

namespace Disc
variable (d : Disc X K f τ) {φ ψ : CompactlySupportedFunctions (Space.n X)}

def pot (φ : CompactlySupportedFunctions (Space.n X)) (a : Ball.V X) : C(X, ℝ) := P (rad X d.r - rad X f) (tr a φ)

theorem potential_nonneg₂ (p : φ.Nonneg) (a x) : 0 ≤ d.pot φ a x := (good_rad d.le).nonneg (φ := tr a φ) (fun _ => p _) x

theorem jensen {h : C(X, ℝ)} (m : h ∈ Space.L.D) (φ a) : Space.L.Δ h (d.pot φ a) = (∫ u, φ u * h (tor (a + u) + d.e)) - bumpMean f φ a h := by
  rw [Δ_eq m, pot, P_def, laplacian_apply_potential ((good_rad d.le).linked _) (isPot_laplacian_of_mem_domain m).mem, mul_diff, d.rad_eq]
  simp [bumpMean, avg_tr_apply, add_comm d.e]

theorem P_le (p : ψ.Nonneg) (l : ∀ u, ψ u ≤ 1) (k : ∀ u v, ψ u ≠ 0 → ψ (u + v) ≠ 0 → v ∈ K) (x) : P (rad X d.r - rad X f) ψ x ≤ τ := by
  have r := (good_rad (X := X) d.le).linked ψ
  have fix : dirac d.e ⊚ (rad X d.r - rad X f) = rad X d.r - rad X f := by
    obtain ⟨ρ, -, e⟩ := rad_factor (X := X) d.le
    rw [← e, mul_diff, ← mul_mul, d.rad_eq, dirac_mul_dirac, d.ball.eq]
  have inv := (potential_mul_eq_conv_rev (dirac d.e) r).2
  rw [← mul_mul, mul_swap (dirac _), mul_mul, fix, ← P_def] at inv
  have value := d.value ψ
  have m : P _ ψ ∈ _ := potential_mem_domain r
  have lap : Δ (P _ ψ) = _ := laplacian_potential r
  have top : P _ ψ far = _ := potential_far r
  generalize P (rad X d.r - rad X f) ψ = g at *
  have m' := sub_mem m (const_mem τ)
  have z := eq_far (sup_mem m' (zero_mem _)) (by
    rw [Δ_sup m', map_sub, map_smul, Δ_one, smul_zero, sub_zero, lap, mul_diff, d.rad_eq]
    refine sub_nonpos.2 ((avg_eq_zero fun u h => ?_).trans_le (p.avg.mul (isRad_rad f).pos fun _ => le_sup_right))
    have : g (d.e + tor u) = τ * ψ u := by simpa [d.ball.neg, value u (k u · h)] using congrArg (· (tor u)) inv.symm
    simpa [this, d.pos] using l u) x
  simpa [top, d.pos.le] using z

theorem sum_le {Q B : Set (Ball.V X)} (l : ∀ u, φ u ∈ Icc 0 1) (q : ∀ u, φ u ≠ 0 → u ∈ Q) (k : (B + Q) - (B + Q) ⊆ K) {s : Finset (Ball.V X)} (m : ∀ a ∈ s, a ∈ B)
    (sep : (s : Set (Ball.V X)).Pairwise (· - · ∉ Q - Q)) (w) (μ : Meas X) : ∑ a ∈ s, |μ (d.pot φ (w + a))| ≤ ‖μ‖ * τ := by
  have at' (u) : (∑ a ∈ s, tr (w + a) φ) u = ∑ a ∈ s, φ (u - (w + a)) := by simp
  have sum (x) : ∑ a ∈ s, d.pot φ (w + a) x ≤ τ := by
    simpa only [map_sum, ContinuousMap.sum_apply, pot] using d.P_le (ψ := ∑ a ∈ s, tr (w + a) φ) (fun u => at' u ▸ Finset.sum_nonneg fun _ _ => (l _).1) (fun u => by
      rw [at']
      by_cases z : ∑ a ∈ s, φ (u - (w + a)) = 0
      · simp [z]
      obtain ⟨a, i, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero z
      rw [Finset.sum_eq_single_of_mem a i fun b j n => by_contra fun e => sep j i n ⟨_, q _ h, _, q _ e, by dsimp only; abel⟩]; exact (l _).2) (fun u v x y => by
      obtain ⟨a, i, x⟩ := Finset.exists_ne_zero_of_sum_ne_zero (at' _ ▸ x)
      obtain ⟨b, j, y⟩ := Finset.exists_ne_zero_of_sum_ne_zero (at' _ ▸ y)
      exact k ⟨_, add_mem_add (m b j) (q _ y), _, add_mem_add (m a i) (q _ x), by dsimp only; abel⟩) x
  have := (le_abs_self _).trans <| abs_apply_le μ (h := ∑ a ∈ s, (SignType.sign (μ (d.pot φ (w + a))) : ℝ) • d.pot φ (w + a)) <| Ball.norm_le fun x => by
    rw [ContinuousMap.sum_apply]
    refine ((Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun a _ => ?_)).trans (sum x)
    have p := d.potential_nonneg₂ (fun u => (l u).1) (w + a) x
    cases SignType.sign (μ (d.pot φ (w + a))) <;> simp [abs_of_nonneg p, p]
  simpa using this

end Disc
end FormsAsCovers.Blur.Curves
