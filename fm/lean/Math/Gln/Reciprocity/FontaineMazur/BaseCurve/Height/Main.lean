import Gln.Reciprocity.FontaineMazur.BaseCurve.Height.SubspaceCutBySteps
import Gln.Reciprocity.FontaineMazur.BaseCurve.Height.BalancedDivisorOpposite

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {S : Stairs G.toBundle P}

theorem Span.exists_cut (T : Span S) {ν : ℝ → ℝ} {ε l : ℝ} (hν : IsBalancedDivisor ν)
    (pos : 0 < deg ν) (lt : deg ν < 1) (hε : 0 < ε) (hl : 0 < l) :
    ∃ X : ℕ → G.Sub, X ≤ T.span ∧
      (∀ {a b b' s s' : ℝ}, a < b' → b' < b → b ≤ a + 1 / 2 → 0 < s' → s' < s → s • block a b ≤ ν →
        ∃ M, T.Holds M (s' • block a b') ∧
          Tendsto (fun n => relVal (T.span n ⊓ M n) (X n) / val (T.span n)) atTop (𝓝 0)) ∧
      ∀ᶠ n in atTop, (X n).DegGE (T.κ n *
        (l * (val (X n) - deg ν * val (T.span n)) - ((1 - deg ν) * wt ν + ε) * val (T.span n))) := by
  obtain ⟨u₀, o, mem, opp, ht, acute⟩ := T.exists_opposites hν pos
  obtain ⟨q, one_le, var, small⟩ := T.exists_deviation
  choose F' sub card using fun n => Finset.exists_subset_card_eq (s := T.F n) (n := ⌊deg ν * (T.F n).card⌋₊)
    (Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) lt.le))
  have share : IsShare T.F F' (deg ν) := ⟨sub, by
    simp only [card]
    exact (tendsto_nat_floor_mul_div_atTop pos.le).comp (tendsto_natCast_atTop_atTop.comp T.tendsto_card)⟩
  have norm : ∀ n, ‖T.c n • S.thin (T.ι n) (u₀ n)‖ ^ 2 = T.c n ^ 2 * T.ι n ^ 4 / 3 := fun n => by
    rw [EuclideanCone.norm_smul, mul_pow, S.norm_thin_sq (T.ι_pos n) (T.ι_le n), mul_div_assoc]
  obtain ⟨K, hK⟩ : ∃ K, l * exp (1 - K) = ε / 5 :=
    ⟨1 - log (ε / 5 / l), by rw [sub_sub_cancel, exp_log (by positivity)]; field_simp⟩
  have cut : ∀ᶠ n in atTop,
      ∃ N ≥ (G.copySum (F' n) fun _ => o n).step (K * q n - (F' n).card * (T.c n ^ 2 * T.ι n ^ 4 / 3)),
      (T.span n ⊓ G.tensor.left N).DegGE (T.κ n * (l * (val (T.span n ⊓ G.tensor.left N) - deg ν * val (T.span n)) -
        ((1 - deg ν) * wt ν + ε) * val (T.span n))) := by
    filter_upwards [one_le, ht (wt ν + ε / 5) (by linarith), T.val_inf_le share lt (exp (1 - K)) (exp_pos _),
      T.tendsto_deg_span.eventually_const_le (show -(ε / 5) < 0 by linarith), share.tendsto.eventually_const_lt pos]
      with n one_le ht bound low nonempty
    obtain ⟨_, hk, _⟩ := T.factors_pos n
    have := T.ι_pos n
    have := T.val_span_pos n
    have := sub_pos.2 lt
    rw [div_pos_iff_of_pos_right hk] at nonempty
    rw [le_div_iff₀ (by positivity)] at low
    have thin : T.c n • S.thin (T.ι n) (u₀ n) ∈ S.cone := S.isSubcone.smul_mem _ _ (S.thin_mem ..)
    have e := S.norm_copySum_sq (F := F' n) fun _ _ => thin
    rw [Finset.sum_const, nsmul_eq_mul, norm] at e
    have hH : StepHtLE (G.copySum (F' n) fun _ => o n) (T.κ n * (wt ν + ε / 5)) := by
      refine (G.stepHtLE_copySum fun _ _ => ht).mono ?_
      rw [Finset.sum_const, nsmul_eq_mul, card, T.κ_eq]
      exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) ht.nonneg).trans_eq (by field_simp)
    obtain ⟨N, le, fin, hN⟩ := exists_cut_of_opposite (η := T.κ n * (ε / 5)) (r := (q n)⁻¹) (l := T.κ n * l)
      (α := (deg ν + exp (1 - K)) * val (T.span n)) (β := (1 - deg ν) * val (T.span n))
      (S.isGaussian_copySum (F := F' n) fun _ _ => thin) (S.isGaussian_copySum fun _ _ => mem n)
      (by rw [e]; positivity) (G.isOpposite_copySum fun _ _ => opp n) hH (by positivity) (by positivity)
      (inv_le_one_of_one_le₀ one_le) (G.filtOn_copySum subset_rfl _) (T.finDeg_span n) (by positivity)
      (by positivity) (fun N on => by linarith [bound N (u₀ n) on]) (K * q n)
    rw [e] at le hN
    have rest : l * exp ((q n)⁻¹ ^ 2 * ((F' n).card * (T.c n ^ 2 * T.ι n ^ 4 / 3)) / 2 - (q n)⁻¹ * (K * q n)) ≤
        ε / 5 := by
      grw [Finset.card_le_card (sub n), var n, ← hK]
      exact le_of_eq (by congr 2; field_simp)
    refine ⟨N, le, fin, ?_⟩
    linear_combination hN + low + (1 - deg ν) * val (T.span n) * T.κ n * rest + T.κ n * val (T.span n) * hK +
      3 / 5 * ε * T.κ n * val (T.span n) * pos.le
  obtain ⟨N, hN⟩ := cut.choice
  refine ⟨fun n => T.span n ⊓ G.tensor.left (N n), fun _ => inf_le_left, ?_, hN.mono fun _ h => h.2⟩
  intro a b b' s s' ab' hb short hs' hs under
  have ab := ab'.trans hb
  obtain ⟨m, lt_m, m_lt⟩ := exists_between (div_lt_div_of_pos_right hs pos)
  have hm : 0 < m := (div_pos hs' pos).trans lt_m
  rw [div_lt_iff₀' pos] at lt_m
  have room : m < 1 / log 2 := m_lt.trans_le <| by
    have := (under b).trans ((le_fold hν.regular hν.nonneg le_rfl b).trans_eq (hν.fold_eq b))
    rw [div_le_iff₀' pos, mul_one_div]
    simpa [block_apply, ab] using this
  have length : b - a ≤ log 2 := by linarith [log_two_gt_d9]
  refine ⟨_, T.holds_step (t := (deg ν * m - s') / 2) share tendsto_const_nhds hm
    ((T.tendsto_ι.eventually_le_const (sub_pos.2 room)).mono fun n h => fits_two (by linarith) length) hb hs'
    (by linarith), ?_⟩
  refine squeeze_zero' (.of_forall fun n => div_nonneg (relVal_nonneg ..) (T.val_span_pos n).le)
    (hN.mono fun n h => ?_) (T.tendsto_relVal_opposite (τ := fun n => K * q n) (t := (deg ν * m - s') / 2) sub mem
      (fun n => by rw [(opp n).norm_eq, norm]) (S.stairs_mem m a b) (S.norm_le_one (fits_two room.le length) hm ab)
      (acute m a b s hm ab under m_lt) (by linarith) (by simpa [mul_div_assoc] using small.const_mul K))
  refine div_le_div_of_nonneg_right ?_ (T.val_span_pos n).le
  dsimp only
  rw [inf_comm _ (G.tensor.left (N n)), relVal_inf_eq_of_le inf_le_left]
  exact relVal_mono le_rfl (G.tensor.left_mono h.1)

end FontaineMazurTheory.FirstCurve
