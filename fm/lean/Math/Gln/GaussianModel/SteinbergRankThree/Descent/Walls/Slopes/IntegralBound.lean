import Gln.GaussianModel.SteinbergRankThree.Descent.Walls.Slopes.RankDegreeBound
import Gln.GaussianModel.MaassForms.RichFields.DirectIntegral

namespace SteinbergRankThree.Descent.Slopes
open GaussianFoundations GaussianFoundations.Nullstellensatz HarderNarasimhanLattice Filter Topology Set MeasureTheory

variable {L : Type*} [Lattice L] [BoundedOrder L] [RankLattice L] {P Q : L → Prop} {d φ G : L → ℝ} {E : GaussianFoundations.Flag L}
  (h : IsShadow Q φ E) (q : GaussianFoundations.Flag.IsLat Q) (f : Supermodular φ 0 1)
include h q f

theorem ae_near : ∀ᵐ t, ∀ ε > 0, ∃ δ > 0, ∀ Z, Q Z → φ (E t) - t * rk (E t) ≤ φ Z - t * rk Z + δ → dist Z (E t) ≤ ε := by
  have m : Antitone fun t => rk (E t) := fun _ _ l => rk_mono (E.antitone l)
  filter_upwards [m.countable_not_continuousAt.ae_notMem volume] with t c ε e
  obtain ⟨η, p, c⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (Metric.tendsto_nhds.1 (not_not.1 c) (ε / 3) (by positivity))
  refine ⟨η * (ε / 3), by positivity, fun Z z l => le_of_mul_le_mul_left ?_ p⟩
  have a := (abs_lt.1 (c (x := t - η) (by simp [abs_of_pos p]))).2.le
  have b := (abs_lt.1 (c (x := t + η) (by simp [abs_of_pos p]))).1.le
  rw [dist_eq_excess_add_excess, excess_eq_rank_sub_rank_inf₂, excess_eq_rank_sub_rank_inf₂, inf_comm (E t)]
  linear_combination l + f.add_le Z (E t) + h.max (t - η) (q.sup z (h.mem t)) + h.max (t + η) (q.inf z (h.mem t)) + h.max t (h.mem (t - η)) +
    h.max t (h.mem (t + η)) + η * (a + b) + (t - η) * rk_sup_add_inf Z (E t)

theorem ae_unique : ∀ᵐ t, ∀ Z, Q Z → φ (E t) - t * rk (E t) ≤ φ Z - t * rk Z → Z = E t :=
  (ae_near h q f).mono fun _ n Z z l => eq_of_forall_dist_le fun ε e => have ⟨_, p, n⟩ := n ε e; n Z z (by linarith)

theorem integral_le [CompleteSpace L] (S : HarderNarasimhanLattice P rk fun X => -d X) (closed : ∀ ψ : L → ℝ, Continuous ψ → IsClosed {X | P X ∧ d X ≤ ψ X}) (pos : ∀ X, 0 ≤ d X)
    (p : Pair P ⊥ ⊤) (bot : d ⊥ = 0) (top : d ⊤ = 0) (sub : ∀ X, P X → Q X) (dense : ∀ X, Q X → X ∈ closure {X | P X})
    (safe : ∀ x y μ, Pair P x y → S.Le x y μ → G y - G x ≤ μ * (φ y - φ x)) :
    (∀ᵐ t ∂volume.restrict (Ioo 0 1), P (E t)) ∧ IntegrableOn (fun t => d (E t)) (Ioo 0 1) ∧ ∫ t in Ioo 0 1, d (E t) ≤ G ⊥ - G ⊤ := by
  classical
  have := S.isComplete_of_closed fun c => by simpa only [le_neg (a := c)] using closed _ continuous_const
  have (ε : ℝ) (e : 0 < ε) : ∃ B : ℝ → L, Antitone B ∧ (∀ t, P (B t)) ∧ (∀ t Z, P Z → φ Z - t * rk Z ≤ φ (B t) - t * rk (B t) + ε * d Z) ∧
      IntegrableOn (fun t => d (B t)) (Ioo 0 1) ∧ ∫ t in Ioo 0 1, d (B t) ≤ G ⊥ - G ⊤ := by
    let T : HarderNarasimhanLattice P rk fun X => φ X + ε * -d X := .ofRank (fun {X Y} x y => ⟨S.sup x y, S.inf x y, by linear_combination f.add_le X Y + ε * S.supermodular x y⟩)
      ⟨φ ⊤, fun X _ => by linear_combination f.ge (le_top (a := X)) + ε * pos X⟩
    have := T.isComplete_of_closed fun c => by
      convert closed (fun X => (φ X - c) / ε) ((f.continuous.sub continuous_const).div_const _) using 4
      rw [le_div_iff₀ e]; constructor <;> intro <;> linarith
    obtain ⟨i, l⟩ := le_integral_step S T f e safe p (fun X _ _ l => by linear_combination f.ge l + ε * (pos X + top))
      fun X _ l _ => by linear_combination f.le l + ε * (pos X + bot)
    refine ⟨_, T.step_anti p, T.step_mem p, fun t Z z => ?_, by simpa using (i.mono_set Ioo_subset_Icc_self).fun_neg, ?_⟩
    · linear_combination T.le_h0 p z bot_le le_top (-t) + T.h0_step p t + ε * pos (T.step ⊥ ⊤ t)
    · rw [intervalIntegral.integral_neg, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at l; linarith
  choose B anti mem max int le using fun n : ℕ => this (1 / (n + 1)) (by positivity)
  have lim : ∀ᵐ t, Tendsto (B · t) atTop (𝓝 (E t)) := (ae_near h q f).mono fun t near => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε e => by
    obtain ⟨δ, e, near⟩ := near ε e
    have c : Continuous fun Z => φ Z - t * rk Z + δ := by have := f.continuous; fun_prop
    obtain ⟨Z, z, l⟩ := ((mem_closure_iff_frequently.1 (dense _ (h.mem t))).and_eventually ((c.tendsto _).eventually_const_lt (lt_add_of_pos_right _ e))).exists
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (d Z)).eventually_le_const ((zero_mul _).trans_lt (sub_pos.2 l))] with n k
    exact near _ (sub _ (mem n t)) (by linarith [max n t Z z])
  let H (X) : ENNReal := if P X then .ofReal (d X) else ⊤
  have low : LowerSemicontinuous H := lowerSemicontinuous_iff_isClosed_preimage.2 fun c => by
    cases c with
    | top => simp
    | coe c =>
      convert closed (fun _ => c) continuous_const using 1
      ext X; by_cases x : P X <;> simp [H, x, ENNReal.ofReal_le_iff_le_toReal]
  borelize L
  have m {B : ℝ → L} (a : Antitone B) : Measurable fun t => H (B t) := low.measurable.comp a.stronglyMeasurable.measurable
  have main : ∫⁻ t in Ioo 0 1, H (E t) ≤ .ofReal (G ⊥ - G ⊤) := by
    refine (lintegral_mono_ae (ae_restrict_of_ae (lim.mono fun t l => ?_))).trans ((lintegral_liminf_le (u := atTop) fun n => m (anti n)).trans
      (liminf_le_of_frequently_le' (.of_forall fun n => ?_)))
    · exact (le_liminf_iff).2 fun c k => l.eventually (low _ c k)
    · simp only [H, mem, ite_true, ← ofReal_integral_eq_lintegral_ofReal (int n) (.of_forall fun _ => pos _)]
      exact ENNReal.ofReal_le_ofReal (le n)
  have fin := (main.trans_lt ENNReal.ofReal_lt_top).ne
  have lt := ae_lt_top (m E.antitone) fin
  have ae : ∀ᵐ t ∂volume.restrict (Ioo 0 1), P (E t) := lt.mono fun t l => by by_contra n; simp [H, n] at l
  have e : (fun t => (H (E t)).toReal) =ᵐ[volume.restrict (Ioo 0 1)] fun t => d (E t) := ae.mono fun t x => by simp [H, x, pos]
  refine ⟨ae, (integrable_toReal_of_lintegral_ne_top (m E.antitone).aemeasurable fin).congr e, ?_⟩
  rw [← integral_congr_ae e, integral_toReal (m E.antitone).aemeasurable lt]
  exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg fun _ => pos _).trans (le 0)) main

end SteinbergRankThree.Descent.Slopes
