import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.Defs
import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.RandomPoints.Radii
import Gln.GaussianModel.RankTwo.Points.RandomPoints.FixedRatioExcess

noncomputable section
namespace RankTwoForms.Congruence.Rows
open GaussianFoundations Maass Lattices Planes Points Filter Topology MeasureTheory Passage Real
variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : RayPrime}

theorem classOf_mod (g) : (classOf p g).2.2 % p = residue p g := by
  rw [← ZMod.val_natCast, classOf, basisClass, cast_secondSlope, secondSlope, Ring.inverse_eq_inv, residue]

variable [Sheaves L] [Places L]

theorem typical_near (Y : Coordinate W) : ∀ᶠ F in typicalFar W, ∀ 𝒰, Passes Y.toRules F 𝒰 → ∀ δ > (0 : ℝ), ∀ ε > 0,
    ∀ᶠ r : ℝ in atTop, ∀ l : Leg × Leg, l.1 = δ → l.2 = δ / r → ∃ θ > 0, ∀ᶠ i in F.𝒰, (mean (𝒰 i) fun g => (testAt (power W (F.p i) 1) (F.v i)).dist θ
      (Y.val (onLine (basis (neighbour (F.p i) g)) l (residue (F.p i) g))) (Y.val ⟨g, l.1 * (F.p i).leg, l.2, 0⟩)) ≤ ε := by
  filter_upwards [Blocks.HasRate.typical (limitEx_rate Y) false] with F h 𝒰 P δ d ε e
  filter_upwards [h (ε / 4) (by positivity), tendsto_log_atTop.eventually_ge_atTop |log δ|] with r h large l e₁ e₂
  have h := (h l (by rw [e₁, e₂, div_div_cancel₀ d.ne']) (by rw [e₁]; linarith [abs_nonneg (log δ)])).self_of_nhds
  obtain ⟨⟨θ, t⟩, h⟩ := exists_lt_of_ciInf_lt (h.trans_lt (show ε / 4 < ε / 3 by linarith))
  let m : Member := ⟨1, ![l.1, l.2]⟩
  have third : 0 < ε / 3 := by positivity
  refine ⟨θ, t, ?_⟩
  filter_upwards [Tendsto.eventually_lt_const h (tendsto_ultrafilterLimitMean _ _ (by fun_prop)), (P.tendsto m θ).eventually_lt_const third,
    F.tendsto_cofinite.eventually ((eventually_div_prime 4 third).and (eventually_far_le m))] with i a b ⟨c, s⟩
  generalize F.p i = p, F.v i = v at *
  let φ (z : Lattices.Lat × ℕ × ℕ) :=
    (testAt (power W p 1) v).dist θ (Y.val (onLine (basis z.1) l (z.2.2 % p))) (Y.member (far p (crossing p z.1 z.2.1 z.2.2)) m)
  have z z : φ z ∈ Set.Icc 0 1 := ⟨testAt_dist_nonneg .., (testAt_dist_le ..).trans (Y.dist_le_one ..)⟩
  have : Bdd φ := .of_mem z
  have law := le_of_abs_le (abs_mean_classOf (P.le i) p (φ := φ) (measurable_testAt_dist_prime (power W · 1) (p := fun _ => p) (v := fun _ => v) (θ := fun _ => θ)
    (measurable_of_class (X := fun B a => Y.val (onLine B l (a.2 % p))) fun _ => Blocks.continuous_val _ 0 (continuous_mul_const _))
    (measurable_crossing ..)) fun _ => (abs_of_nonneg (z _).1).trans_le (z _).2)
  have k := classLaw_le (p := p) z fun Λ y x n => by simp only [φ, Rules.member, Y.val_eq (near_crossing_mod n s), le_refl]
  have e : ((Weight.ofMeasure volume).prod ((slopes p).prod (slopes p))) φ < ε / 3 := lt_of_eq_of_lt (by
    simp only [Blocks.bases, Weight.prod_apply, Weight.map_apply, Weight.IsFinite.comm (slopes p) (slopes p) fun y x => φ (_, y, x)]
    simp [φ, m, Blocks.nearAt, Blocks.farAt, Rules.member, Member.problem, crossing, rowBasis]) a
  refine le_trans (b := mean (𝒰 i) fun g => φ (classOf p g) + passError Y.toRules m θ p v g)
    (Weight.mono _ (fun g => ?_) (bdd_testAt_dist ..) ((this.comp _).add (bdd_passError ..))) (by rw [Weight.map_add]; linear_combination law + k + e + b + c)
  rw [passError, Tests.dist_comm _ _ (Y.member ..), ← classOf_mod]
  exact (testAt_dist_triangle ..).trans_eq (congrArg _ (by simp [m, Rules.member, Member.problem, cross]))

end RankTwoForms.Congruence.Rows
