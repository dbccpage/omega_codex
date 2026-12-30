import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.GeometricRank.Poles.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Strong.Cancel
open Grand Grand.Limit FormsAsCovers.Graph FormsAsCovers.Graph.GraphBandOrders Filter Topology NumberField Finset
open Robustness.Polytopes (IsHull)

variable {n : ℕ} [NeZero n] [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [RankOne n] [IsGauss (Fld n)] {P₀ P ι : Type} [Divisors P₀] [Divisors P] {π : P → P₀} {c : P₀ → Chain n}
  {K : Set P₀} {s θ : ℝ} {𝒰 : Submodule ℚ (P → ℝ)}

theorem isHull_sup [Fintype ι] [Nonempty ι] {v : ι → P → ℝ} (k : ∀ i, IsHull (v i)) : ∃ Q, IsHull Q ∧ ∀ p, IsGreatest (.range (v · p)) (Q p) :=
  ⟨_, univ.sup'_induction univ_nonempty v (fun _ a _ b => IsHull.sup a b) fun i _ => k i, fun p => by
    rw [Finset.sup'_apply]; exact ⟨(exists_mem_eq_sup' ..).imp fun _ k => k.2.symm, Set.forall_mem_range.2 fun i => le_sup' (v · p) (mem_univ i)⟩⟩

theorem isHull_sum {t : Finset ι} {v : ι → P → ℝ} (k : ∀ i, IsHull (v i)) : IsHull (∑ i ∈ t, v i) := sum_induction _ _ (fun _ _ => .add) (.of_unit (zero_mem _)) fun i _ => k i

theorem abs_top_le {u v : ι → ℝ} {a b e} (x : IsGreatest (.range u) a) (y : IsGreatest (.range v) b) (near : ∀ i, |u i - v i| ≤ e) : |a - b| ≤ e := by
  obtain ⟨⟨i, rfl⟩, j, rfl⟩ := And.intro x.1 y.1
  exact abs_le.2 ⟨by linarith only [(abs_le.1 (near j)).1, x.2 ⟨j, rfl⟩], by linarith only [(abs_le.1 (near i)).2, y.2 ⟨i, rfl⟩]⟩

variable (c) in
def positiveProfileUnit (p : P₀) : ℝ := (c p).G (thetaUnit n 0).1

omit [Divisors P₀] in
theorem beam_eq_graph_mul_profile {p σ} (f : (c p).IsFixed) (plain : IsPlain (c p)) (on : graph (c p) σ ≠ 0) : (∀ t, graph (c p) t ≠ 0 → t = σ) ∧ positiveProfileUnit c p = graph (c p) σ * profile n σ := by
  have only := densityTime_square (c := c p) ▸ ((exists_pure n).choose_spec (s := σ) f plain (by simp) on).only
  exact ⟨only, ((hasSum_thetaUnit f (isFinite_of_graph f on) 0).unique (hasSum_single σ fun t ne => mul_eq_zero_of_left (not_imp_comm.1 (only t) ne) _)).trans (by rw [sub_zero])⟩

variable (chains : IsChains c) (pulls : Summit.Exact.Pulls π) (zone : ∀ p ∈ K, IsPlain (c p) ∧ ∃ σ, |σ - s| ≤ 1 / 10 ∧ graph (c p) σ ≠ 0)
include chains zone

theorem abs_le_mul_beam_and_approx (φ) : (∀ᶠ C in atTop, ∀ p ∈ K, |(c p).G φ| ≤ C * positiveProfileUnit c p) ∧ ∀ θ > 0, ∃ χ, ∀ p ∈ K, |(c p).G χ - abs ((c p).G φ)| ≤ θ * positiveProfileUnit c p := by
  obtain ⟨x, x0, low⟩ := (isCompact_closedBall s (1 / 10)).exists_forall_le' (decays_profile n 0).choose_spec.continuous.continuousOn fun σ _ => profile_pos (le_two n) σ
  obtain ⟨M, pure⟩ := exists_pure n
  obtain ⟨C, bound⟩ := exists_ratio s M (exists_moved (squareFrame n) φ).choose
  refine ⟨(eventually_ge_atTop (|C| / x)).mono fun _ large p m => ?_, fun θ pos => (exists_plus s φ (half_pos (mul_pos pos x0))).elim fun χ plus => ⟨χ + χ - φ, fun p m => ?_⟩⟩ <;>
    obtain ⟨plain, σ, near, on⟩ := zone p m <;> have z := (graph_nonneg ..).lt_of_ne' on <;> rw [(beam_eq_graph_mul_profile (chains.fixed p) plain on).2]
  · have := bound (pure (chains.fixed p) plain near on) (by rwa [densityTime_square]); have := profile_pos (le_two n) σ
    grw [← large, ← low σ near, ← le_abs_self C, ← ‹|_ / _| ≤ C›, ← (exists_moved (squareFrame n) φ).choose_spec, densityTime_square, square, smul_inv_smul, abs_div, abs_of_pos z]
    exact le_of_eq (by field_simp)
  replace plus := plus (chains.fixed p) plain near on
  grw [← low σ near, map_sub, map_add]; clear * - plus; grind

include pulls in
set_option maxHeartbeats 1600000 in
theorem fits_of_max (theta_unit_approx : ∀ δ > 0, ∃ w ∈ units P₀, w ∘ π ∈ 𝒰 ∧ Tiny π K δ (w - positiveProfileUnit c)) {Z : P → ℝ}
    (limit : ∀ θ > 0, ∃ Q, IsMax {v | ∃ f, ∃ χ ∈ units P₀, χ ∘ π ∈ 𝒰 ∧ v = (c · |>.G f) + χ} Q ∧ ∀ p, |Z p - Q (π p)| ≤ θ * majorant p) : Fits π K 𝒰 Z := fun θ pos => by
  classical
  obtain ⟨Q, ⟨ι, _, v, mem, top⟩, near⟩ := limit θ pos
  choose f χ unit own ev using mem
  have _ : Nonempty ι := (top (Divisors.nonempty P₀).some).1.nonempty; have r0 : (0 : ℝ) < Fintype.card ι := by positivity
  have hΘ : IsHull (positiveProfileUnit c) := .of_unit (chains.unit _)
  obtain ⟨m, size⟩ := (pulls hΘ.convex).exists_size
  obtain ⟨η, η0, small⟩ : ∃ η : ℚ, (0 : ℝ) < η ∧ 5 * Fintype.card ι * m * η ≤ θ / 2 := (exists_pos_mul_lt (half_pos pos) _).elim fun _ k => (exists_rat_btwn k.1).imp fun _ =>
    .imp_right fun l => k.2.le.trans' (mul_le_mul_of_nonneg_left l.le (by have := size.nonneg; positivity))
  obtain ⟨N, N0, bound⟩ := ((eventually_gt_atTop 0).and ((tendsto_natCast_atTop_atTop.atTop_mul_const η0).eventually (eventually_all.2 fun i => (abs_le_mul_beam_and_approx chains zone (f i)).1))).exists
  obtain ⟨w, uw, ow, R, diff, less, close⟩ := theta_unit_approx (θ / 2 / (N * η)) (by positivity)
  choose a cut using fun i (z : ℤ) => (abs_le_mul_beam_and_approx chains zone (f i - (z * η : ℝ) • (thetaUnit n 0).1)).2 η η0
  let J := ι → Icc (-N : ℤ) N; have _ : Nonempty J := ⟨fun _ => ⟨0, by simp⟩⟩
  obtain ⟨y, ey, uy, oy⟩ : ∃ y : J → ι → P₀ → ℝ, (∀ k i p, y k i p = (k i).1 * η * w p + χ i p) ∧ (∀ k i, y k i ∈ units P₀) ∧ ∀ k i, y k i ∘ π ∈ 𝒰 :=
    ⟨fun k i => ((k i).1 * η : ℚ) • w + χ i, by simp [Rat.smul_def], fun _ i => add_mem (Submodule.smul_of_tower_mem _ _ uw) (unit i), fun _ i => add_mem (𝒰.smul_mem _ ow) (own i)⟩
  obtain ⟨o⟩ := ‹Nonempty ι›
  choose S hS tops using fun k => isHull_sup fun i => IsHull.of_unit (uy k i)
  have hT (k) : IsHull (S k - y k o) := sub_eq_add_neg (S k) _ ▸ (hS k).add (.of_unit (neg_mem (uy k o)))
  obtain ⟨A, hA, best⟩ := isHull_sup fun k : J => (isHull_sum (t := univ.erase k) hT).add (.of_unit (neg_mem (add_mem (uy k o) (chains.unit (∑ i, a i (k i))))))
  obtain ⟨Q', hQ, same⟩ := isHull_sup (v := v) fun i => .of_unit (ev i ▸ add_mem (chains.unit _) (unit i))
  refine ⟨Q, A, ∑ k, (S k - y k o), ⟨(funext fun p => (same p).unique (top p)) ▸ hQ, hA, isHull_sum hT⟩,
    ⟨⟨J → ι, inferInstance, fun g => ∑ k, (y k (g k) ∘ π - y k o ∘ π), fun _ => sum_mem fun _ _ => sub_mem (oy ..) (oy ..), fun p => ?_⟩, sum_nonneg fun k _ p => sub_nonneg.2 ((tops k p).2 ⟨o, rfl⟩)⟩,
    near, (N * η : ℝ) • R - (-(5 * Fintype.card ι * η) : ℝ) • positiveProfileUnit c, .sub (diff.elim fun _ k => 
      ⟨_, k.1.smul (t := N * η) (by positivity), by rw [← smul_add]; exact k.2.smul (by positivity)⟩)
      (isDiff_of (.of_unit (Submodule.smul_mem _ _ (chains.unit _)))), fun p => ?_, fun p mem => ?_⟩
  · simp only [Function.comp_apply, Finset.sum_apply]
    exact ⟨⟨fun k => (tops k (π p)).1.choose, sum_congr rfl fun k _ => congrArg (· - _) (tops k (π p)).1.choose_spec⟩,
      Set.forall_mem_range.2 fun _ => sum_le_sum fun k _ => sub_le_sub_right ((tops k _).2 ⟨_, rfl⟩) _⟩
  · have x : positiveProfileUnit c (π p) ≤ _ := le_of_abs_le (size p)
    dsimp; grw [neg_mul, sub_neg_eq_add, x, less, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]; nlinarith only [small, majorant_pos p]
  have Θ0 : 0 < positiveProfileUnit c p := let ⟨plain, σ, _, on⟩ := zone p mem; (beam_eq_graph_mul_profile (chains.fixed p) plain on).2 ▸ mul_pos ((graph_nonneg ..).lt_of_ne' on) (profile_pos (le_two n) σ)
  obtain ⟨D, eD⟩ : ∃ D : J → ℝ, ∀ k, ∑ i, |(c p).G (f i) - (k i).1 * η * positiveProfileUnit c p| = D k := ⟨_, fun _ => rfl⟩
  have first (k : J) : |(c p).G (∑ i, a i (k i)) - D k| ≤ Fintype.card ι * (η * positiveProfileUnit c p) := by
    rw [← eD, map_sum, ← sum_sub_distrib, ← nsmul_eq_mul]; exact (abs_sum_le_sum_abs ..).trans (sum_le_card_nsmul _ _ _ fun i _ => by simpa [positiveProfileUnit] using cut i (k i) p mem)
  have second (k : J) : |Q p - S k p| ≤ D k + N * η * R p := abs_top_le (top p) (tops k p) fun i => by
    rw [ev, ey, Pi.add_apply, add_sub_add_right_eq_sub, ← eD]
    refine (abs_sub_le ..).trans (add_le_add (single_le_sum (f := fun i => |(c p).G (f i) - (k i).1 * η * positiveProfileUnit c p|) (fun _ _ => abs_nonneg _) (mem_univ i)) ?_)
    rw [← mul_sub, abs_mul, abs_mul, abs_of_pos η0, abs_sub_comm]; gcongr; exacts [mod_cast abs_le.2 (mem_Icc.1 (k i).2), close p mem]
  obtain ⟨k, third⟩ : ∃ k, D k ≤ Fintype.card ι * (η * positiveProfileUnit c p) := by
    have z := mul_pos η0 Θ0; have l (i) := abs_le.1 (bound i p mem)
    have inside (i) : ⌊(c p).G (f i) / (η * positiveProfileUnit c p)⌋ ∈ Icc (-N : ℤ) N := mem_Icc.2 ⟨Int.le_floor.2 ((le_div_iff₀ z).2 (by push_cast; linarith only [(l i).1])),
      Int.cast_le.1 ((Int.floor_le _).trans ((div_le_iff₀ z).2 (by push_cast; linarith only [(l i).2])))⟩
    refine ⟨fun i => ⟨_, inside i⟩, ?_⟩
    rw [← eD, ← nsmul_eq_mul (Fintype.card ι)]; dsimp only
    exact sum_le_card_nsmul _ _ _ fun i _ => by rw [mul_assoc, abs_of_nonneg (Int.sub_floor_div_mul_nonneg _ z)]; exact (Int.sub_floor_div_mul_lt _ z).le
  obtain ⟨⟨j, x⟩, z⟩ := And.intro (best p).1 ((best p).2 ⟨k, rfl⟩)
  simp only [sum_erase_eq_sub (mem_univ _), Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at x z ⊢
  have : 0 < Fintype.card ι * (η * positiveProfileUnit c p) := by positivity
  exact abs_le.2 ⟨by linarith only [z, (abs_le.1 (first k)).2, (abs_le.1 (second k)).1, third, this], by linarith only [x, (abs_le.1 (first j)).1, (abs_le.1 (second j)).2, this]⟩

end FormsAsCovers.Summit.Prime.Strong.Cancel
