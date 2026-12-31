import Gln.GaussianModel.RankTwo.Points.RandomPoints.GenericRanks
import Gln.GaussianModel.RankTwo.Points.RandomPoints.LiouvilleInequality.SmallPoints
import Gln.GaussianModel.RankTwo.Points.Values.GenericMeanCriterion

noncomputable section
namespace RankTwoForms.Points
open GaussianFoundations GaussianFoundations.Galois Maass Lattices Planes Filter Topology MeasureTheory ValuedField Real
open GaussianFoundations.Motives (Qbar)
variable {τ : Scale} {L Ω : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} [Tensor Ω] [Complete Ω] {S : GenericSurface Ω} (σ : SmallNumbers W) (t : Test)

theorem typical_small_loss (Y : Rules W) (r : ∀ a, (t.x a).1.isRight) {y : Leg} (m : y.log.1 ∈ Set.Icc 0 2) :
    ∀ᶠ F in typicalFar W, ∀ ε > 0, ∃ θ : Set.Ioi (0 : ℝ), ∀ᶠ i in F.𝒰, ((σ.points (dyadicBase (F.p i))).pow t.n fun z =>
      RandomLegLoss.lossOf (testAt (power W (F.p i) 1) (F.v i)) θ t.mat (t.atLeg Y (y * Leg.real (dyadicBase (F.p i))) z)) ≤ ε := by
  refine typicalFar_exists_le (f := fun (θ : Set.Ioi (0 : ℝ)) P p v => (σ.points P).pow t.n fun z => RandomLegLoss.lossOf (testAt (power W p 1) v) θ t.mat (t.atLeg Y (y * Leg.real P) z))
    (fun θ => ⟨fun _ _ => ?_, ?_, fun _ => ?_⟩) fun ε e => ?_
  · exact Weight.IsFinite.nonneg _ fun _ => (RandomLegLoss.lossOf_mem ..).1
  · exact .of_mem fun _ => Weight.mem_Icc _ fun _ => RandomLegLoss.lossOf_mem ..
  · exact Weight.IsFinite.measurable _ fun _ => by unfold RandomLegLoss.lossOf; fun_prop
  obtain ⟨C, -, h⟩ := RandomLegLoss.exists_mean_ht_le σ Y
  obtain ⟨θ, o, l⟩ := ((eventually_gt_atTop 0).and ((tendsto_id.const_div_atTop (∑ a ∈ (Fintype.ofFinite _).elems, C * RandomLegLoss.legSize 0 (t.x a).2)).eventually_le_const e)).exists
  let _ := Fintype.ofFinite t.α
  choose k r using fun a => Sum.isRight_iff.1 (r a)
  use ⟨θ, o⟩
  filter_upwards [eventually_all.2 fun a => h (t.x a).2, eventually_gt_atTop 0] with P h pos
  have b a (z : Fin t.n → G × Qbar) : Bdl (perm (t.p a) (Y.member ⟨(z (k a)).1, y * Leg.real P, 1, (z (k a)).2⟩ (t.x a).2)) := by simpa using! Y.bdl _
  calc
    _ = (σ.points P).pow t.n fun z => dyadicMean W P fun p v => RandomLegLoss.lossOf (testAt (power W p 1) v) θ t.mat (t.atLeg Y (y * Leg.real P) z) := by
      simp only [dyadicMean, Weight.div_const, Weight.map_sum, Weight.const_mul]
      congr! 3; exact Weight.IsFinite.integral _ fun _ => (integrable_const _).sub (integrable_testAt ..)
    _ ≤ (σ.points P).pow t.n fun z => (∑ a, ht (Y.member ⟨(z (k a)).1, y * Leg.real P, 1, (z (k a)).2⟩ (t.x a).2)) / θ / P := Weight.IsFinite.mono _ fun z => by
      simp only [Test.atLeg, Test.block, blockOf, r, Sum.elim_inr]
      have B := Class.sigma _ (b · z)
      grw [RandomLegLoss.dyadicMean_loss_le _ P o B, ← ht_nonneg (Class.map _ B), ← ht_nonneg (Class.inf _ B (Class.comap _ (Class.bot _))), sub_zero, sub_zero]
      gcongr; exact ((Y.weighted_block t.p).ht_le fun a => (t.x a).2.problem ⟨(z (k a)).1, y * Leg.real P, 1, (z (k a)).2⟩).trans_eq (one_mul _)
    _ ≤ (∑ a, C * RandomLegLoss.legSize 0 (t.x a).2 * P) / θ / P := by
      simp only [Weight.div_const, Weight.map_sum]; gcongr with a
      exact le_of_eq_of_le ((σ.points P).pow_eval (fun z => ht (Y.member ⟨z.1, y * Leg.real P, 1, z.2⟩ (t.x a).2)) (k a)) (h a y.log m)
    _ ≤ ε := by rwa [← Finset.sum_mul, div_right_comm, mul_div_cancel_right₀ _ (by positivity)]

variable {Y : Coordinate W} (R : S.Realises Y)

theorem typical_small_test (r : ∀ a, (t.x a).1.isRight) : ∀ᶠ F in typicalFar W, ∀ ε > 0, ∃ θ > 0, ∀ᶠ i in F.𝒰,
    t.rank Y.toRules ≤ ((σ.points (dyadicBase (F.p i))).pow t.n fun z => testAt (power W (F.p i) 1) (F.v i) θ t.mat (t.atLeg Y.toRules (F.p i).leg z)) + ε := by
  filter_upwards [eventually_countable_forall.2 fun k : Σ N, LegGroup N => typical_small_loss σ t Y.toRules r (y := k.2.leg)
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), (div_le_one_of_le₀ (mod_cast k.2.1.2.le) (Nat.cast_nonneg _)).trans one_le_two⟩] with F h ε e
  obtain ⟨δ, d, small⟩ := exists_pos_mul_lt (div_pos e three_pos) (Nat.card t.α : ℝ)
  obtain ⟨N, fine⟩ := exists_nat_one_div_lt (div_pos (pow_pos d 2) Y.C_pos)
  obtain ⟨k, near⟩ := F.𝒰.eventually_exists_iff.1 (.of_forall fun i => exists_legGroup N.succ_pos (mem_dyadicBase (F.p i)))
  obtain ⟨θ, loss⟩ := h ⟨_, k⟩ _ (div_pos e three_pos)
  dsimp only at loss; generalize k.leg = y at loss near
  have base := tendsto_dyadicBase.comp F.tendsto
  have norm i : (y * Leg.real (dyadicBase (F.p i)) : Leg) = (y * dyadicBase (F.p i) : ℝ) := by rw [Leg.coe_mul, Leg.coe_real (by unfold dyadicBase; positivity)]
  refine ⟨θ, θ.2, ?_⟩
  filter_upwards [loss, (t.tendsto_rank σ Y base (((tendsto_natCast_atTop_atTop.comp base).const_mul_atTop y.pos).congr fun i => (norm i).symm)
    (.of_forall fun i => (norm i).le)).eventually_le_const (div_pos e three_pos), near] with i loss rank near
  replace near := near.trans (c := δ ^ 2 / Y.C) (mod_cast fine.le)
  have := Fintype.ofFinite t.α
  have close z : dist (t.atLeg Y.toRules (y * Leg.real (dyadicBase (F.p i))) z) (t.atLeg Y.toRules (F.p i).leg z) ≤ ε / 3 := by
    refine (dist_sigma ..).trans_le ((Finset.sum_le_card_nsmul _ _ δ fun a _ => ?_).trans (by simpa using small.le))
    obtain ⟨k, r⟩ := Sum.isRight_iff.1 (r a)
    simp only [r, Sum.elim_inr, Emb.dist_eq, Rules.member, Member.problem_mk, mul_one]
    refine le_of_sq_le_sq ((Y.dist_near (h := δ ^ 2 / Y.C) ?_).trans_eq (mul_div_cancel₀ _ Y.C_pos.ne')) d.le
    exact Near.of_legs (by simpa [offset, sub_sub, add_comm y.log] using near) (by simpa using (norm_nonneg _).trans near)
  have := Weight.IsFinite.mono ((σ.points (dyadicBase (F.p i))).pow t.n) fun z => add_le_add
    ((testAt_le_add_dist (power W (F.p i) 1) (F.v i) θ t.mat _ _).trans (add_le_add_right (close z) _))
    (neg_abs_le (rk ((t.atLeg Y.toRules (y * Leg.real (dyadicBase (F.p i))) z).map t.mat) - t.rank Y.toRules))
  simp only [RandomLegLoss.lossOf, Weight.map_add, Weight.map_sub, Weight.map_neg, Weight.const, Weight.IsMean.mass_eq, Function.comp] at this loss rank
  linarith

theorem typical_passes (same : SameMeans Y.toRules) : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → (F.sample R f).Passes F.w t := by
  obtain ⟨σ⟩ := nonempty_smallNumbers W
  filter_upwards [same.small σ, eventually_imp_distrib_left.2 (typical_small_test (Y := Y) σ t)] with F like ge f emb
  have l := (Weight.isLimit_ultralimit F.𝒰 fun i => σ.points (dyadicBase (F.p i))).pow t.n
  let B := t.block fun g m => f (S.const.toLin (S.value g m))
  have defin : F.limit.Definable fun z : F.I → Fin t.n → G × Qbar => B fun k => F.value Y.toRules (z · k) :=
    .block (by rintro ⟨_ | k, m⟩; exacts [.const _, F.definable_value_pi _ k m]) ..
  have on (z : F.I → Fin t.n → G × Qbar) x m : HasLim fun i =>
      Sum.elim (fun g => Y.member (.ofPoint g (F.p i).leg 1)) (fun k => Y.member ⟨(z i k).1, (F.p i).leg, 1, (z i k).2⟩) x m := by cases x <;> dsimp only [Sum.elim] <;> infer_instance
  have _ (z : F.I → _) : HasLim fun i => t.atLeg Y.toRules (F.p i).leg (z i) := by dsimp only [Test.atLeg, Test.block, blockOf]; infer_instance
  have mean (Φ : _ → ℝ) (m : Measurable fun z : F.I → Fin t.n → G × Qbar => Φ (B fun k => F.value Y.toRules (z · k))) (b : Bdd Φ) :
      (F.w.pow t.n fun z => Φ ((F.sample R f).block t z)) = ((Weight.ulim F.𝒰 fun i => σ.points (dyadicBase (F.p i))).pow t.n).map (fun z i k => z k i)
        fun z => Φ (F.limit.lim fun i => t.atLeg Y.toRules (F.p i).leg (z i)) := by
    refine (like.pow (fun V => Φ (B V)) m (b.comp _)).symm.trans ?_
    rw [Weight.map_pow]
    refine Weight.congr (.pow ..) fun z => congrArg Φ ?_
    have := on fun i k => z k i
    simp only [B, Test.atLeg, Test.block, blockOf, F.limit.lim_sigma, F.limit.lim_perm, emb.value, Far.value_fromLine]
    congrm Lin.Sub.sigma fun a => perm _ ?_; cases (t.x a).1 <;> rfl
  refine ⟨fun {ε} _ e => ?_, fun {ε} r e => (ge r ε e).imp fun θ ⟨o, h⟩ => ⟨o, ?_⟩⟩
  · rw [Weight.ae_iff, ← t.rank_eq R]
    have meas := (measurableSet_le (defin.map t.mat).measurable_rk (measurable_const (a := t.rank Y.toRules + ε))).compl
    refine (mean ({X | ¬rk (Lin.Sub.map t.mat X) ≤ t.rank Y.toRules + ε}.indicator fun _ => 1)
      ((measurable_const (a := (1 : ℝ))).indicator meas) (by fun_prop)).trans ((Weight.ae_iff _).1 ?_)
    refine ((l.ae_iff (p := fun i z => |rk ((t.atLeg Y.toRules (F.p i).leg z).map t.mat) - t.rank Y.toRules| ≤ ε)).2 ?_).mono fun z h =>
      F.limit.rk_map_lim_le (h.mono fun _ h => sub_le_iff_le_add'.1 (le_of_abs_le h))
    simp only [not_le]
    exact squeeze_zero (by simp) (fun _ => Weight.prob_gt_le _ (fun _ => abs_nonneg _) e) (zero_div ε ▸
      (t.tendsto_rank σ Y (c := 2) (tendsto_dyadicBase.comp F.tendsto) (F.tendsto_real.congr fun i => (F.p i).coe_leg.symm)
        (.of_forall fun i => (F.p i).coe_leg.trans_le (mod_cast le_dyadicBase _))).div_const ε)
  have b : Bdd (test (K := F.K) θ t.mat) := .of_le (fun _ => test_nonneg _ _) fun _ => test_le_rk _ _
  rw [mean _ (defin.measurable_test _) b, ← t.rank_eq R]
  exact ge_of_tendsto ((l.tendsto (f := fun i z => testAt (power W (F.p i) 1) (F.v i) θ t.mat (t.atLeg Y.toRules (F.p i).leg z))
    (fun _ => F.limit.tendsto_test_lim _ _) (b.comp _)).add_const ε) h

theorem typical_generic_of (same : SameMeans Y.toRules) : ∀ᶠ F in typicalFar W, ∀ f, F.Embeds R f → (F.sample R f).IsGeneric F.w := by
  obtain ⟨T, c, h⟩ := S.hasCriterion
  filter_upwards [(eventually_countable_ball c).2 fun t _ => typical_passes t R same] with F k f e
  exact h _ _ (fun m ε p => (Metric.equicontinuousAt_iff_right.1 (F.equicontinuous_value _ m) ε p).mono fun _ l => .of_forall fun z =>
    (dist_comm ..).trans_le (l z).le) fun t m => k t m f e

end RankTwoForms.Points
