import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.LevelClosure
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Entropy.InfiniteFrequencyValue
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

theorem Entropy.tendsto_halves (C : ℝ) : Tendsto (fun k : ℕ => C / 2 ^ k) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)

theorem exists_germ_limit {α L : Type*} [MetricSpace L] [CompleteSpace L] {l : Filter α} {X : ℕ → α → L} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ k, ∀ᶠ u in l, dist (X k u) (X (k + 1) u) ≤ C / 2 / 2 ^ k) :
    ∃ Y : α → L, ∀ k, ∀ᶠ u in l, dist (X k u) (Y u) ≤ C / 2 ^ k := by
  obtain ⟨Z, zero, succ⟩ : ∃ Z : ℕ → α → L, Z 0 = X 0 ∧
      ∀ k u, Z (k + 1) u = if dist (Z k u) (X (k + 1) u) ≤ C / 2 / 2 ^ k then X (k + 1) u else Z k u :=
    ⟨Nat.rec (X 0) fun k Z u => if dist (Z u) (X (k + 1) u) ≤ C / 2 / 2 ^ k then X (k + 1) u else Z u, rfl, fun _ _ => rfl⟩
  have step (u k) : dist (Z k u) (Z (k + 1) u) ≤ C / 2 / 2 ^ k := by
    rw [succ]; split_ifs with le
    exacts [le, by rw [dist_self]; positivity]
  have same (k) : ∀ᶠ u in l, Z k u = X k u := by
    induction k with
    | zero => simp [zero]
    | succ k ih => filter_upwards [ih, h k] with u eq le; rw [succ, eq, if_pos le]
  choose Y lim using fun u => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two (step u))
  exact ⟨Y, fun k => (same k).mono fun u eq => eq ▸ dist_le_of_le_geometric_two_of_tendsto (step u) (lim u) k⟩

namespace Value

variable {Λ Λ' : DepthSpace} {G : Ground Λ} {H : Ground Λ'} (v : Value G H) {P : PrimeDepths Λ} {𝓠 : Filter ℕ} [thick : IsThick 𝓠]
  {ι : Type*} {F : Filter ι} {X Y : ι → ℝ → G.Sub} {A B : ℝ → G.Sub} {ε : ℝ}

theorem eventually_val (h : Fine P atTop 𝓠 F X) (pos : 0 < ε) : ∀ᶠ i in F, ∀ᶠ u in atTop, |val (X i u) - val (v (X i))| ≤ ε := by
  obtain ⟨Q, mem, h⟩ := h (ε / 4) (by positivity)
  obtain ⟨s, hs, share⟩ := thick.exists_share Q mem
  filter_upwards [h] with i hi
  obtain ⟨a, near⟩ := hi.exists_val share hs
  have := le_of_tendsto ((v.tendsto_val (X i)).sub_const a).abs (v.le_atTop near)
  filter_upwards [near] with u hu
  rw [abs_le] at *
  constructor <;> linarith

theorem eventually_dist (hX : Fine P atTop 𝓠 F X) (hY : Fine P atTop 𝓠 F Y) (pos : 0 < ε) :
    ∀ᶠ i in F, ∀ᶠ u in atTop, dist (X i u) (Y i u) ≤ dist (v (X i)) (v (Y i)) + ε := by
  filter_upwards [v.eventually_val (hX.sup hY) (half_pos pos), v.eventually_val (hX.inf hY) (half_pos pos)] with i sup inf
  filter_upwards [sup, inf] with u sup inf
  simp only [MetricLattice.dist_eq, abs_le, v.map_sup, v.map_inf] at *
  linarith

theorem tendsto_val_atTop (h : Algebraic P atTop 𝓠 A) : Tendsto (fun u => val (A u)) atTop (𝓝 (val (v A))) := by
  obtain ⟨a, lim⟩ := h.exists_tendsto_val
  rwa [tendsto_nhds_unique (v.tendsto_val A) (lim.mono_left v.le_atTop)]

theorem tendsto_relVal_atTop (hA : Algebraic P atTop 𝓠 A) (hB : Algebraic P atTop 𝓠 B) :
    Tendsto (fun u => relVal (A u) (B u)) atTop (𝓝 (relVal (v A) (v B))) := by
  simpa only [relVal, v.map_inf] using (v.tendsto_val_atTop hA).sub (v.tendsto_val_atTop (hA.inf hB))

theorem tendsto_dist_atTop (hA : Algebraic P atTop 𝓠 A) (hB : Algebraic P atTop 𝓠 B) :
    Tendsto (fun u => dist (A u) (B u)) atTop (𝓝 (dist (v A) (v B))) := by
  simpa only [dist_eq_relVal_add_relVal] using (v.tendsto_relVal_atTop hA hB).add (v.tendsto_relVal_atTop hB hA)

theorem isClosed_algebraic : IsClosed (v '' {A | Algebraic P atTop 𝓠 A}) := by
  refine isClosed_of_closure_subset fun S hS => ?_
  have (k : ℕ) : ∃ A, Algebraic P atTop 𝓠 A ∧ dist S (v A) < 1 / 2 ^ k := by
    obtain ⟨_, ⟨A, hA, rfl⟩, lt⟩ := Metric.mem_closure_iff.1 hS (1 / 2 ^ k) (by positivity)
    exact ⟨A, hA, lt⟩
  choose A hA near using this
  obtain ⟨B, lim⟩ := exists_germ_limit (X := A) (C := 3) (by norm_num) fun k =>
    (v.tendsto_dist_atTop (hA k) (hA (k + 1))).eventually_le_const
      ((dist_triangle_left _ _ S).trans_lt ((add_lt_add (near k) (near (k + 1))).trans_eq (by ring)))
  refine ⟨B, Algebraic.of_approx fun ε pos => ?_, (dist_le_zero.1 (ge_of_tendsto' (Entropy.tendsto_halves 4) fun k => ?_)).symm⟩
  · obtain ⟨k, le⟩ := ((Entropy.tendsto_halves 3).eventually_le_const pos).exists
    exact ⟨A k, hA k, (lim k).mono fun _ h => h.trans le⟩
  · exact (dist_triangle _ (v (A k)) _).trans ((add_le_add (near k).le (v.dist_le (lim k))).trans_eq (by ring))

variable (P) in
def rational : Coefficients H where
  carrier := v '' {R | Rational P atTop R}
  isClosed := v.isClosed_algebraic
  bot := ⟨_, Algebraic.bot, v.map_bot⟩
  top := ⟨_, Algebraic.top, v.map_top⟩
  sup := by rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩; exact ⟨_, Algebraic.sup hA hB, v.map_sup A B⟩
  inf := by rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩; exact ⟨_, Algebraic.inf hA hB, v.map_inf A B⟩
  rename f := by rintro _ ⟨A, hA, rfl⟩; exact ⟨_, Algebraic.map hA _, v.map_rename f A⟩

end Value

end FontaineMazurTheory.Monodromy
