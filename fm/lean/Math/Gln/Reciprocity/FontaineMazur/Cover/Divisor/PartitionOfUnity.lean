import Gln.Reciprocity.FontaineMazur.Cover.Divisor.ThinBumps

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {D : Pt K → ℝ} {r ε : ℝ} {p : (Pt K → ℝ) → Prop}

theorem IsBump.ball_induction (h : IsBump D) (pos : 0 < r) (zero : p 0)
    (step : ∀ D c, IsBump D → (∀ D', IsBump D' → (∀ x, D' x ≠ 0 → D x ≠ 0 ∧ r < dist x c) → p D') → p D) : p D := by
  obtain ⟨s, -, fin, cover⟩ := h.3.isCompact.finite_cover_balls pos
  replace cover (x) (hx : D x ≠ 0) : ∃ c ∈ s, dist x c < r := by simpa using cover (subset_tsupport _ hx)
  induction s, fin using Set.Finite.induction_on generalizing D with
  | empty => rwa [show D = 0 from funext fun x => by simpa using cover x]
  | @insert c s _ _ ih =>
    exact step D c h fun D' h' out => ih h' fun x hx => by simpa [(out x hx).2.not_gt] using cover x (out x hx).1

theorem IsBump.exists_partition (h : IsBump D) (pos : 0 < r) : ∃ (n : ℕ) (F : Fin n → Pt K → ℝ) (x : Fin n → Pt K),
    ∑ i, F i = D ∧ ∀ i, IsBump (F i) ∧ (IsTest D → IsTest (F i)) ∧ 0 < F i (x i) ∧ ∀ y, F i y ≠ 0 → dist y (x i) < r := by
  apply h.ball_induction (r := r / 4) (by positivity)
  · exact ⟨0, ![], ![], by simp⟩
  intro D c h ih
  obtain ⟨χ, hχ, le, one, near⟩ := exists_plateau_ball c (show r / 4 < r / 2 by linarith)
  have rest : Smooth (1 - χ) := (smooth_const 1).sub hχ.smooth
  obtain ⟨n, F, x, sum, all⟩ := ih _ (h.mul_left rest.continuous (sub_nonneg.2 le)) fun x hx =>
    ⟨right_ne_zero_of_mul hx, not_le.1 fun le => by simp [one x le] at hx⟩
  replace all (i) := (all i).imp_right (And.imp_left fun f (t : IsTest D) => f (t.mul_left rest))
  by_cases e : χ * D = 0
  · exact ⟨n, F, x, by linear_combination sum - e, all⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 e
  have b := h.mul_left hχ.continuous hχ.2
  refine ⟨n + 1, Fin.cons (χ * D) F, Fin.cons z x, by rw [Fin.sum_cons, sum]; ring,
    Fin.cases ⟨b, hχ.1.mul, (b.1 z).lt_of_ne' hz, fun y hy => ?_⟩ all⟩
  exact (dist_triangle_right y z c).trans_lt (by linarith [near y (left_ne_zero_of_mul hy), near z (left_ne_zero_of_mul hz)])

theorem IsBump.exists_split (h : IsBump D) (c : Pt K) (hr : 0 < r) (pos : 0 < ε) : ∃ A B, IsBump A ∧ IsBump B ∧
    A + B ≤ D ∧ deg D ≤ deg A + deg B + ε ∧ ∃ ρ ∈ Icc r (2 * r), (∀ x, A x ≠ 0 → dist x c < ρ) ∧ ∀ x, B x ≠ 0 → ρ < dist x c := by
  let f (m : ℝ) (x : Pt K) := smoothTransition (1 - m * (dist x c - r))
  let g (m : ℝ) (x : Pt K) := smoothTransition (m * (dist x c - r) - 1)
  have hA (m) : IsBump (f m * D) := h.mul_left (by fun_prop) fun _ => smoothTransition.nonneg _
  have hB (m) : IsBump (g m * D) := h.mul_left (by fun_prop) fun _ => smoothTransition.nonneg _
  have f0 {m x} (le : 1 ≤ m * (dist x c - r)) : f m x = 0 := smoothTransition.zero_of_nonpos (by linarith)
  have g0 {m x} (le : m * (dist x c - r) ≤ 1) : g m x = 0 := smoothTransition.zero_of_nonpos (by linarith)
  have le (m) : f m * D + g m * D ≤ D := fun x => by
    have (a : ℝ) := mul_le_of_le_one_left (h.apply_nonneg x) (smoothTransition.le_one a)
    rcases le_total 1 (m * (dist x c - r)) with le | le
    · simp only [Pi.add_apply, Pi.mul_apply, f0 le, zero_mul, zero_add]; exact this _
    · simp only [Pi.add_apply, Pi.mul_apply, g0 le, zero_mul, add_zero]; exact this _
  have lim : Tendsto (fun m => deg (f m * D + g m * D)) atTop (𝓝 (deg D)) := by
    refine tendsto_integral_filter_of_dominated_convergence D (.of_forall fun m => ((hA m).add (hB m)).integrable.1)
      (.of_forall fun m => .of_forall fun x => (norm_of_nonneg (((hA m).add (hB m)).1 x)).trans_le (le m x))
      h.integrable (.of_forall fun x => tendsto_nhds_of_eventually_eq ?_)
    rcases le_or_gt (dist x c - r) 0 with le | gt
    · filter_upwards [eventually_ge_atTop 0] with m hm
      have := mul_nonpos_of_nonneg_of_nonpos hm le
      simp [g0 (this.trans zero_le_one), show f m x = 1 from smoothTransition.one_of_one_le (by linarith)]
    · filter_upwards [(tendsto_id.atTop_mul_const gt).eventually_ge_atTop 2] with m (hm : 2 ≤ m * _)
      simp [f0 (one_le_two.trans hm), show g m x = 1 from smoothTransition.one_of_one_le (by linarith)]
  obtain ⟨m, near, large⟩ := ((lim.eventually_const_le (sub_lt_self _ pos)).and (eventually_ge_atTop r⁻¹)).exists
  have hm : 0 < m := (inv_pos.2 hr).trans_le large
  have one := mul_inv_cancel₀ hm.ne'
  exact ⟨_, _, hA m, hB m, le m, by linarith [(hA m).deg_add (hB m)], r + m⁻¹,
    ⟨by linarith [inv_pos.2 hm], by linarith [inv_le_of_inv_le₀ hr large]⟩,
    fun x hx => not_le.1 fun le => left_ne_zero_of_mul hx (f0 (by nlinarith)),
    fun x hx => not_le.1 fun le => left_ne_zero_of_mul hx (g0 (by nlinarith))⟩

theorem IsBump.exists_test_inside (h : IsBump D) (pos : 0 < ε) :
    ∃ F, IsTestDivisor F ∧ F ≤ D ∧ deg D ≤ deg F + ε ∧ ∀ x ∈ tsupport F, D x ≠ 0 := by
  obtain ⟨F, hF, le, -, near, θ, hθ, strict⟩ := h.exists_test_below pos
  refine ⟨F, hF, le, near, fun x hx => ?_⟩
  obtain ⟨y, hy, close⟩ := Metric.mem_closure_iff.1 hx θ hθ
  linarith [strict y x hy close.le, hF.apply_nonneg y]

theorem IsBump.exists_cells (h : IsBump D) (hr : 0 < r) (pos : 0 < ε) :
    ∃ (n : ℕ) (F : Fin n → Pt K → ℝ) (x : Fin n → Pt K), ∑ i, F i ≤ D ∧ deg D ≤ ∑ i, deg (F i) + ε ∧
      (Pairwise fun i j => Disjoint (tsupport (F i)) (tsupport (F j))) ∧
      ∀ i, IsTestDivisor (F i) ∧ 0 < F i (x i) ∧ ∀ y, F i y ≠ 0 → dist y (x i) < r := by
  suffices key : ∀ ε > 0, ∃ (n : ℕ) (F : Fin n → Pt K → ℝ) (x : Fin n → Pt K), ∑ i, F i ≤ D ∧ deg D ≤ ∑ i, deg (F i) + ε ∧
      (Pairwise fun i j => Disjoint (tsupport (F i)) (tsupport (F j))) ∧ (∀ i, ∀ y ∈ tsupport (F i), D y ≠ 0) ∧
      ∀ i, IsTestDivisor (F i) ∧ 0 < F i (x i) ∧ ∀ y, F i y ≠ 0 → dist y (x i) < r from
    let ⟨n, F, x, a, b, c, _, d⟩ := key ε pos; ⟨n, F, x, a, b, c, d⟩
  apply h.ball_induction (r := r / 4) (by positivity)
  · exact fun ε pos => ⟨0, ![], ![], by simp [pos.le]⟩
  intro D c h ih ε pos
  have third : 0 < ε / 3 := by positivity
  obtain ⟨A, B, hA, hB, le, near, ρ, ⟨ρ₁, ρ₂⟩, inner, outer⟩ := h.exists_split c (r := r / 4) (by positivity) third
  have ne (x) (hx : A x ≠ 0 ∨ B x ≠ 0) : D x ≠ 0 := by
    have := hA.apply_nonneg x; have := hB.apply_nonneg x; have : A x + B x ≤ D x := le x
    grind only
  obtain ⟨n, F, x, sum, nearB, apart, inside, all⟩ := ih B hB (fun x hx => ⟨ne x (.inr hx), ρ₁.trans_lt (outer x hx)⟩) _ third
  obtain ⟨T, hT, below, nearA, insideA⟩ := hA.exists_test_inside third
  have sum' := (add_le_add below sum).trans le
  have inside' (i y hy) := ne y (.inr (inside i y hy))
  by_cases e : T = 0
  · subst e
    exact ⟨n, F, x, by simpa using sum', by linarith [deg_zero (K := K)], apart, inside', all⟩
  obtain ⟨z, hz⟩ := Function.ne_iff.1 e
  have off (i) : Disjoint (tsupport T) (tsupport (F i)) :=
    disjoint_left.2 fun y a b => (inner y (insideA y a)).not_gt (outer y (inside i y b))
  have close (y) (hy : T y ≠ 0) := inner y (insideA y (subset_tsupport _ hy))
  refine ⟨n + 1, Fin.cons T F, Fin.cons z x, by rwa [Fin.sum_cons], by simp [Fin.sum_univ_succ]; linarith,
    pairwise_fin_succ_iff.2 ⟨fun i => (off i).symm, off, apart⟩, Fin.cases (fun y hy => ne y (.inl (insideA y hy))) inside',
    Fin.cases ⟨hT, (hT.2 z).lt_of_ne' hz, fun y hy => ?_⟩ all⟩
  exact (dist_triangle_right y z c).trans_lt (by linarith [close y hy, close z hz])

theorem IsBump.path_induction (h : IsBump D) (pos : 0 < r) (zero : p 0)
    (step : ∀ B F x, IsBump B → IsBump F → (IsTest D → IsTest B ∧ IsTest F) → B + F ≤ D → 0 < F x →
      (∀ y, F y ≠ 0 → dist y x < r) → ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t → t + s ≤ 1 → t • D + s • B + s • F ≤ D →
        p (t • D + s • B) → p (t • D + s • B + s • F)) : p D := by
  obtain ⟨n, F, x, sum, all⟩ := h.exists_partition pos
  have le (T : Finset (Fin n)) (j) (out : j ∉ T) : ∑ i ∈ T, F i + F j ≤ D := by
    rw [add_comm, ← Finset.sum_insert out, ← sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun i => (all i).1.1
  have steps := eventually_all.2 fun T : Finset (Fin n) => eventually_all.2 fun j => eventually_imp_distrib_left.2 fun out : j ∉ T =>
    step (∑ i ∈ T, F i) (F j) (x j) (.sum fun i _ => (all i).1) (all j).1
      (fun t => ⟨.sum fun i _ => (all i).2.1 t, (all j).2.1 t⟩) (le T j out) (all j).2.2.1 (all j).2.2.2
  obtain ⟨M, steps, hM⟩ := (((tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop).eventually steps).and
    (eventually_gt_atTop 0)).exists
  simp only [Function.comp] at steps
  have hs : (0 : ℝ) < (M : ℝ)⁻¹ := by positivity
  have one : (M : ℝ) * (M : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  generalize (M : ℝ)⁻¹ = s at steps hs one
  suffices ∀ m ≤ M, p ((m * s) • D) by simpa [one] using this M le_rfl
  intro m hm
  induction m with
  | zero => simpa
  | succ m ih =>
    have fits : m * s + s ≤ 1 := by nlinarith [show (m + 1 : ℝ) ≤ M by exact_mod_cast hm]
    suffices ∀ T : Finset (Fin n), p ((m * s) • D + s • ∑ i ∈ T, F i) by simpa [sum, add_mul, add_smul] using this .univ
    intro T
    induction T using Finset.induction with
    | empty => simpa using ih (by omega)
    | insert j T out ih =>
      rw [Finset.sum_insert out, add_comm (F j), smul_add, ← add_assoc]
      refine steps T j out _ (by positivity) fits (fun y => ?_) ih
      have := le T j out y
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
      nlinarith [h.apply_nonneg y]

theorem IsTestDivisor.path_induction (h : IsTestDivisor D) (pos : 0 < r) (zero : p 0)
    (step : ∀ B F x, IsTestDivisor B → IsTestDivisor F → B + F ≤ D → 0 < F x →
      (∀ y, F y ≠ 0 → dist y x < r) → ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ t : ℝ, 0 ≤ t → t + s ≤ 1 → t • D + s • B + s • F ≤ D →
        p (t • D + s • B) → p (t • D + s • B + s • F)) : p D :=
  h.isBump.path_induction pos zero fun B F x hB hF test => step B F x ⟨(test h.1).1, hB.1⟩ ⟨(test h.1).2, hF.1⟩

theorem IsBump.thin_induction (h : IsBump D) (zero : p 0)
    (step : ∀ᶠ ψ in thin K, ∀ L x, IsBump L → L + left x ψ ≤ D → 0 < D x → p L → p (L + left x ψ)) : p D := by
  obtain ⟨r, hr, step⟩ := exists_radius_of_thin step
  refine h.path_induction hr zero fun B F x hB hF _ le hx near => ?_
  filter_upwards [step F x hF hx near, self_mem_nhdsWithin] with s step (hs : 0 < s) t ht _ fits
  specialize step _ x ((h.smul ht).add (hB.smul hs.le))
  simp only [left_left, mul_inv_cancel, left_one] at step
  exact step fits ((add_pos_of_nonneg_of_pos (hB.1 x) hx).trans_le (le x))

theorem IsTestDivisor.thin_induction (h : IsTestDivisor D) (pos : 0 < ε) (zero : p 0)
    (step : ∀ᶠ ψ in thin K, IsTestDivisor ψ → ∀ L x, IsTestDivisor L → L + left x ψ ≤ D → 0 < D x →
      (∃ t ∈ Icc (0 : ℝ) 1, NormLE ε (L - t • D)) → p L → p (L + left x ψ)) : p D := by
  obtain ⟨r, hr, step⟩ := exists_radius_of_thin step
  refine h.path_induction hr zero fun B F x hB hF le hx near => ?_
  filter_upwards [step F x hF.isBump hx near, hB.eventually_normLE_smul pos, self_mem_nhdsWithin]
    with s step small (hs : 0 < s) t ht _ fits
  specialize step ((hF.smul hs.le).left _) _ x ((h.smul ht).add (hB.smul hs.le))
  simp only [left_left, mul_inv_cancel, left_one] at step
  exact step fits ((add_pos_of_nonneg_of_pos (hB.2 x) hx).trans_le (le x)) ⟨t, ⟨ht, by linarith⟩, by simpa⟩

theorem IsTestDivisor.exists_path (h : IsTestDivisor D) (pos : 0 < ε) (hp : ∀ᶠ ψ in thin K, IsTestDivisor ψ → p ψ) :
    ∃ (n : ℕ) (L : ℕ → Pt K → ℝ), L 0 = 0 ∧ L n = D ∧
      (∀ i ≤ n, IsTestDivisor (L i) ∧ L i ≤ D ∧ ∃ t ∈ Icc (0 : ℝ) 1, NormLE ε (L i - t • D)) ∧
      ∀ i < n, ∃ ψ x, IsTestDivisor ψ ∧ p ψ ∧ 0 < D x ∧ L (i + 1) = L i + left x ψ := by
  obtain ⟨n, L, first, last, all⟩ := h.thin_induction pos (p := fun A => ∃ (n : ℕ) (L : ℕ → Pt K → ℝ), L 0 = 0 ∧ L n = A ∧
      ∀ i < n, (IsTestDivisor (L i) ∧ L i ≤ D ∧ ∃ t ∈ Icc (0 : ℝ) 1, NormLE ε (L i - t • D)) ∧
        ∃ ψ x, IsTestDivisor ψ ∧ p ψ ∧ 0 < D x ∧ L (i + 1) = L i + left x ψ) ⟨0, 0, by simp⟩ <| by
    filter_upwards [hp] with ψ hp hψ A x hA le hx near ⟨n, L, first, last, all⟩
    refine ⟨n + 1, fun i => if i ≤ n then L i else A + left x ψ, by simpa, by simp, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with lt | rfl
    · simpa only [if_pos lt.le, if_pos (show i + 1 ≤ n from lt)] using all i lt
    · simp only [le_refl, if_true, last]
      exact ⟨⟨hA, (le_add_of_nonneg_right (hψ.left x).2).trans le, near⟩, ψ, x, hψ, hp hψ, hx, by simp⟩
  refine ⟨n, L, first, last, fun i hi => ?_, fun i hi => (all i hi).2⟩
  rcases hi.lt_or_eq with lt | rfl
  · exact (all i lt).1
  · rw [last]; exact ⟨h, le_rfl, 1, by simp, by simpa using NormLE.zero pos.le⟩

theorem IsBump.exists_combination_le (h : IsBump D) (pos : 0 < ε) : ∃ r > 0, ∀ χ, IsBump χ → 0 < deg χ →
    (∀ x, χ x ≠ 0 → dist x 1 < r) → ∃ (n : ℕ) (a : Fin n → ℝ) (y : Fin n → Pt K), (∀ i, 0 ≤ a i ∧ 0 < D (y i)) ∧
      deg D ≤ ∑ i, a i + ε ∧ ∀ z, ∑ i, a i * left (y i) χ z ≤ D z * deg χ := by
  obtain ⟨A, hA, le, -, near, θ, hθ, strict⟩ := h.exists_test_below pos
  refine ⟨θ, hθ, fun χ hχ χpos small => ?_⟩
  obtain ⟨η, hη, lt⟩ := exists_pos_mul_lt (mul_pos hθ χpos) (deg A)
  obtain ⟨δ, hδ, unif⟩ := Metric.uniformContinuous_iff.1 hχ.uniformContinuous _ hη
  obtain ⟨n, F, y, sum, all⟩ := hA.isBump.exists_partition hδ
  have Apos (i) : 0 < A (y i) :=
    (all i).2.2.1.trans_le ((sum ▸ Finset.single_le_sum (f := F) (fun i _ => (all i).1.1) (Finset.mem_univ i) : F i ≤ A) _)
  have degs : ∑ i, deg (F i) = deg A := by rw [← sum, deg_sum fun i _ => (all i).1.integrable]
  refine ⟨n, fun i => deg (F i), y, fun i => ⟨deg_nonneg (all i).1.1, (Apos i).trans_le (le _)⟩, by rwa [degs], fun z => ?_⟩
  have key (x) (hx : A x ≠ 0) (ne : χ (x⁻¹ * z) ≠ 0) : A x + θ ≤ D z := strict x z hx (by simpa using (small _ ne).le)
  rcases lt_or_ge (D z) θ with low | high
  · have (i : Fin n) : χ ((y i)⁻¹ * z) = 0 := by_contra fun ne => by linarith [key _ (Apos i).ne' ne, Apos i]
    simpa [this] using mul_nonneg (h.apply_nonneg z) χpos.le
  have cont : Continuous fun x => χ (x⁻¹ * z) := hχ.2.comp (by fun_prop)
  have each (i) : (χ ((y i)⁻¹ * z) - η) * deg (F i) ≤ ∫ x, χ (x⁻¹ * z) * F i x :=
    (all i).1.isDivisor.le_integral_mul ((all i).1.integrable_mul cont) fun x hx => by
      linarith [(abs_lt.1 (unif (a := x⁻¹ * z) (b := (y i)⁻¹ * z) (by simpa using (all i).2.2.2 x hx.ne'))).1]
  have total := Finset.sum_le_sum (s := .univ) fun i _ => each i
  rw [← integral_finset_sum _ fun i _ => (all i).1.integrable_mul cont] at total
  simp only [← Finset.mul_sum, ← Finset.sum_apply, sum, sub_mul, Finset.sum_sub_distrib, degs] at total
  have conv : ∫ x, χ (x⁻¹ * z) * A x ≤ ∫ x, χ (x⁻¹ * z) * (D z - θ) :=
    integral_mono (hA.integrable_mul cont) ((hχ.integrable.comp_mul_right z).comp_inv.mul_const _) fun x => by
      by_cases e : χ (x⁻¹ * z) = 0
      · simp [e]
      refine mul_le_mul_of_nonneg_left ?_ (hχ.apply_nonneg _)
      by_cases hx : A x = 0
      · linarith
      · linarith [key x hx e]
  rw [integral_mul_const, integral_inv_eq_self (fun x => χ (x * z)), integral_mul_right_eq_self χ] at conv
  simp only [left_apply, mul_comm (deg (F _))]
  change _ ≤ deg χ * _ at conv
  linarith

theorem IsBump.thin_stack (h : IsBump D) (pos : 0 < ε) : ∀ᶠ ψ in thin K, ∃ (n : ℕ) (x : ℕ → Pt K),
    ∑ i ∈ .range n, left (x i) ψ ≤ D ∧ n * deg ψ ≤ deg D ∧ deg D ≤ n * deg ψ + ε ∧ ∀ i < n, 0 < D (x i) := by
  obtain ⟨r, hr, comb⟩ := h.exists_combination_le (half_pos pos)
  refine eventually_thin.2 ⟨r, hr, fun χ hχ χpos small => ?_⟩
  obtain ⟨N, a, y, all, near, le⟩ := comb χ hχ χpos small
  filter_upwards [eventually_pos_and_mul_lt (N * deg χ) (half_pos pos)] with t ⟨ht, lt⟩
  have unit := mul_pos ht χpos
  let m (i) := ⌊a i / (t * deg χ)⌋₊
  have low (i) : m i * (t * deg χ) ≤ a i := (le_div_iff₀ unit).1 (Nat.floor_le (div_nonneg (all i).1 unit.le))
  have high (i) : a i ≤ (m i + 1) * (t * deg χ) := (div_le_iff₀ unit).1 (Nat.lt_floor_add_one _).le
  let x (j : ℕ) : Pt K := if hj : j < ∑ i, m i then y (finSigmaFinEquiv.symm ⟨j, hj⟩).1 else 1
  have below : ∑ j ∈ .range (∑ i, m i), left (x j) (t • χ) ≤ D := fun z => by
    rw [Finset.sum_apply, Finset.sum_range, ← finSigmaFinEquiv.sum_comp, Fintype.sum_sigma]
    simp only [x, Fin.is_lt, dite_true, Fin.eta, Equiv.symm_apply_apply]
    refine le_of_mul_le_mul_right (le_trans ?_ (le z)) χpos
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    simp; nlinarith [low i, hχ.apply_nonneg ((y i)⁻¹ * z)]
  refine ⟨_, x, below, ?_, ?_, fun j hj => by simpa only [x, dif_pos hj] using (all _).2⟩
  · have b (j) := (hχ.smul ht.le).left (x j)
    have := deg_mono (IsBump.sum fun j _ => b j).integrable h.integrable below
    simpa [deg_sum fun j _ => (b j).integrable] using this
  · have := Finset.sum_le_sum (s := .univ) fun i _ => high i
    simp [← Finset.sum_mul, Finset.sum_add_distrib] at this ⊢
    linarith

end FontaineMazurTheory.Cover
