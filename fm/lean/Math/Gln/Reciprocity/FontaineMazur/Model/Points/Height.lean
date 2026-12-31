import Gln.Reciprocity.FontaineMazur.Model.Points.Limit

noncomputable section

open Filter Topology Set MetricLattice CompleteMetricLattice CatZeroCone EuclideanCone
  EuclideanCone.Ultralimit RealFiltration ParabolicBundle FiltrationCone
open scoped NNReal

namespace FontaineMazurTheory.Model.ReceivesFamilies

local notation "𝒰" => hyperfilter ℕ

variable {Λ : DepthSpace} {P : PrimeDepths Λ} {F : Type} [Field F] [NumberField F] {E : Bundle Λ}
  {V : FieldDepths P F}

section

variable {X : AdelicModel F} (π : ReceivesFamilies E V X) {R : ℕ}

theorem neg_height_eq_sum {z : X.M.Filtration} (h : z.HasIntegerJumps R) :
    -X.height z = ∑ j ∈ Finset.range (2 * R), X.deg (z.step (R - j)) := by
  rw [X.height_eq_neg_lovasz_deg, neg_neg, h.lovasz_eq_sum X.degree.deg_bot, X.degree.deg_top, mul_zero,
    sub_zero]

theorem neg_height_le_deg_step {z : X.M.Filtration} (h : z.HasIntegerJumps R) (m : ℤ) :
    -X.height z ≤ X.deg (z.step m) := by
  have nonpos := neg_nonpos.2 (X.height_nonneg z)
  obtain low | low := le_or_gt m (-R)
  · rw [h.isBounded.top _ (mod_cast low)]; exact nonpos.trans X.degree.deg_top.ge
  obtain high | high := lt_or_ge (R : ℤ) m
  · rw [h.isBounded.bot _ (mod_cast high)]; exact nonpos.trans X.degree.deg_bot.ge
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, m = R - j := ⟨(R - m).toNat, by omega⟩
  have := Finset.single_le_sum (f := fun j : ℕ => -X.deg (z.step (R - j)))
    (fun _ _ => neg_nonneg.2 (min_le_left ..)) (Finset.mem_range.2 (show j < 2 * R by omega))
  simpa [neg_height_eq_sum h] using this

theorem eventually_deg_lt {S S'} (h : π.Lim S S') (mem : ∀ k, S k ∈ X.definableSubspaces Unit) {a : ℝ}
    (lt : S'.deg < a) : ∀ᶠ k in 𝒰, X.deg (S k) < a * 2 ^ k := by
  by_contra no
  obtain ⟨T', lim, ge⟩ := π.exists_lim (S := S) (a := a)
    ((Ultrafilter.eventually_not.2 no).mono fun k hk => ⟨mem k, not_lt.1 hk⟩)
  obtain rfl := π.lim_unique h lim fun _ => rfl
  exact lt.not_ge ge.le

theorem exists_isGrid [E.IsNeutral] {z : ℕ → X.M.Filtration} (jumps : ∀ k, (z k).HasIntegerJumps R)
    (mem : ∀ k, (z k).StepsIn (X.definableSubspaces Unit)) {b : ℕ → ℝ} {c : ℝ} (lim : Tendsto b 𝒰 (𝓝 c))
    (le : ∀ k, X.height (z k) ≤ b k * 2 ^ k) : ∃ Z, π.IsGrid R z Z ∧ HtLE Z c := by
  have steps (m : ℤ) : ∃ S', π.Lim (fun k => (z k).step m) S' ∧ S'.DegGE (-(c + 1)) :=
    π.exists_lim <| (lim.eventually_le_const (lt_add_one c)).mono fun k hk => ⟨mem k _, by
      grw [← neg_height_le_deg_step (jumps k), le, hk, neg_mul]⟩
  choose s hs deg using steps
  obtain ⟨Z, grid, fin⟩ : ∃ Z, π.IsGrid R z Z ∧ ∀ a, (Z.step a).FinDeg := by
    refine ⟨_, ⟨jumps, hasIntegerJumps_ofInt (s := s)
      (fun _ _ h => π.lim_le (hs _) (hs _) fun k => (z k).antitone_step (mod_cast h))
      (π.lim_unique (hs _) π.top fun k => (jumps k).isBounded.top _ (by simp))
      (π.lim_unique (hs _) π.bot fun k => (jumps k).isBounded.bot _ (by simp)), fun a => ?_⟩,
      fun a => (deg _).finDeg⟩
    have := hs ⌈a⌉
    simp only [(jumps _).step_ceil] at this
    exact this
  refine ⟨Z, grid, (htLE_of_isFinite grid.limit.isFinite fin).mono ?_⟩
  rw [grid.limit.lovasz_eq_sum Bundle.Sub.deg_bot, Bundle.IsNeutral.deg_top, mul_zero, sub_zero]
  have near (ε : ℝ) (pos : 0 < ε) : -∑ j ∈ Finset.range (2 * R), ((Z.step (R - j)).deg + ε) ≤ c := by
    refine ge_of_tendsto lim ?_
    filter_upwards [(eventually_all_finset (Finset.range (2 * R))).2 fun j _ =>
      π.eventually_deg_lt (grid.step (R - j)) (mem · _) (lt_add_of_pos_right _ pos)] with k hk
    have := Finset.sum_le_sum fun j hj => (hk j hj).le
    rw [← neg_height_eq_sum (jumps k), ← Finset.sum_mul] at this
    exact le_of_mul_le_mul_right (by linarith [le k]) (pow_pos two_pos k)
  exact le_of_tendsto (x := 𝓝[>] 0)
    (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp)))
    (eventually_nhdsWithin_of_forall near)

end

variable [E.IsNeutral] {X : FiltrationCone F} (π : ReceivesFamilies E V X.toAdelicModel)

theorem converges_of_mem {ξ : X} {c : ℝ} (mem : (ξ, c) ∈ limitHeightBounds X) :
    π.Converges ξ (π.point ξ) ∧ HtLE (π.point ξ) c := by
  obtain ⟨R, y, b, rep : Represents y ξ, lim : Tendsto b _ (𝓝 c), hy⟩ := mem
  choose z jumps hz near using fun (n k : ℕ) => ((hy k).smul n).exists_hasIntegerJumps
  choose Z grid le using fun n : ℕ => π.exists_isGrid (jumps n) (hz n · |>.stepsIn) (lim.const_mul (n : ℝ))
    fun k => (hz n k).height_le.trans_eq (by simp [FastGrowingBounds.dyadicScale, mul_assoc])
  obtain ⟨conv, tendsto⟩ := tendsto_point (ξ := ξ) (fun n : ℕ => (grid n).converges (n : ℝ≥0)⁻¹) <|
    tendsto_inv_smul (C := 1) fun n => by
      rw [← (rep.smul n).ofFamily_eq]
      exact dist_ofFamily_le (.of_forall (near n))
  exact ⟨conv, .of_tendsto tendsto tendsto_const_nhds <| (eventually_ne_atTop 0).mono fun n ne => by
    simpa [ne] using (le n).smul (n : ℝ≥0)⁻¹⟩

end FontaineMazurTheory.Model.ReceivesFamilies
