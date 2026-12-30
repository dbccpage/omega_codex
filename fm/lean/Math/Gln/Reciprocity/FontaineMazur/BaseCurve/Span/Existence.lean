import Gln.Reciprocity.FontaineMazur.BaseCurve.Span.FactorProportionSubspaces

noncomputable section

open Filter Topology Real MeasureTheory MetricLattice CatZeroCone EuclideanCone FontaineMazurTheory.Weil
open scoped NNReal RealInnerProductSpace

namespace FontaineMazurTheory.FirstCurve

theorem Stairs.nonempty_span {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} (S : Stairs G.toBundle P) :
    Nonempty (Span S) := by
  obtain ⟨η, -, η_pos, hη⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose L ge many F X h using fun n => ((eventually_ge_atTop n).and <|
    (eventually_pow_le_card 2 23).and (S.eventually_exists_isSpan (η_pos n))).exists
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono ge tendsto_id
  have hL' : Tendsto (fun n => (L n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hL
  have long : ∀ᶠ n in atTop, IsLong (L n) (F n) := .of_forall fun n => (h n).isLong
  have one_le : ∀ n, 1 ≤ kappa (L n) (F n) := fun n => by
    have := (h n).two_le
    rw [kappa_eq, one_le_div (by positivity)]
    exact many n _ (h n).isLong
  refine ⟨{
    F
    ι n := width (L n)
    c n := weight (L n)
    κ n := kappa (L n) (F n)
    ι_pos n := width_pos (h n).two_le
    ι_le n := (width_le (h n).two_le).trans (by norm_num)
    κ_eq _ := rfl
    one_le_κ := one_le
    tendsto_ι := tendsto_width.comp hL
    tendsto_card := tendsto_atTop_mono (fun n => Nat.lt_two_pow_self.le.trans (h n).isLong.le_card) hL
    growth := ?growth
    span := X
    val_span_pos n := (h n).pos
    finDeg_span n := (h n).degGE.1
    tendsto_deg_span := ?height
    le_step := ?step
    val_inf_le := ?share
    relVal_inf_le := ?density
    Holds := S.Holds L F
    holds_zero := holds_zero
    holds_span := holds_of_relVal_le (.of_forall fun n => (h n).holds)
    holds_mono := holds_mono
    holds_inf := holds_inf
    holds_sup _ _ := holds_sup
    holds_step := holds_step hL long
    bezout := ?bezout }⟩
  case growth =>
    refine tendsto_atTop_mono' _ ?_ hL'
    filter_upwards [hL.eventually (eventually_pow_le_card 4 95)] with n big
    have := (h n).two_le
    have := (h n).isLong.card_pos
    rw [kappa_eq, width]
    field_simp
    linarith [big _ (h n).isLong]
  case height =>
    refine squeeze_zero_norm (fun n => ?_) hη
    have := (h n).pos
    have := one_le n
    have := η_pos n
    rw [norm_div, Real.norm_of_nonpos (Bundle.IsNeutral.deg_nonpos (h n).degGE.1),
      Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linear_combination (h n).degGE.2 + η n * val (X n) * one_le n
  case step =>
    intro ε pos
    filter_upwards [hη.eventually_le_const pos, hL.eventually S.eventually_relVal_tails_step_le,
      ((tendsto_pow_atTop (n := 12) (by norm_num)).comp hL').inv_tendsto_atTop.eventually_le_const pos]
      with n small step (large : ((L n : ℝ) ^ 12)⁻¹ ≤ ε) F' sub x t hx ht
    refine ((h n).least _ <| holdsTails_of_le (h n).two_le (by norm_num) fun u =>
      step _ (h n).isLong F' sub x t u hx (le_trans ?_ (ht u))).trans (mul_le_mul_of_nonneg_right small (h n).pos.le)
    have := one_le n
    linear_combination kappa (L n) (F n) * large
  case share =>
    intro F' σ share _ ε pos
    filter_upwards [hη.eventually_le_const (half_pos pos),
      share.tendsto.eventually_le_const (lt_add_of_pos_right σ (half_pos pos))] with n small near N u hN
    rw [← S.profileSum_eq_copySum fun mem => (h n).isLong.zero (share.subset n mem)]
    have key := (h n).share _ (share.subset n) N u hN
    have := (h n).pos
    rw [relVal] at key
    linear_combination key + val (X n) * (small + ε / 2 * tailShare_nonneg (S.profileSum (L n) (F' n) u) N +
      mul_le_mul_of_nonneg_right near (sub_nonneg.2 (tailShare_le_one (S.isGaussian_profileSum (L n) (F' n) u) N)))
  case density =>
    intro ε pos
    filter_upwards [hη.eventually_le_const pos] with n small F' sub N N' hN hN'
    have := (h n).two_le
    have := (h n).pos
    have := relVal_nonneg N N'
    rw [show (weight (L n) : ℝ) ^ 2 * width (L n) ^ 4 = (L n : ℝ) ^ 2 by rw [coe_weight, width]; field_simp]
    exact ((h n).density F' sub N N' hN hN').trans (by gcongr)
  case bezout =>
    intro M D holds step nonneg lt
    refine squeeze_zero' (.of_forall fun n => div_nonneg (relVal_nonneg ..) (h n).pos.le) ?_ hη
    filter_upwards [holds.eventually_relVal_le hL long step nonneg lt] with n hn
    exact (div_le_iff₀ (h n).pos).2 ((h n).least _ hn)

end FontaineMazurTheory.FirstCurve
