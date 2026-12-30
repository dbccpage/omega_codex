import Gln.GaussianModel.RankTwo.Congruence.Rows.Block.RandomPoints.Radii
import Gln.GaussianModel.RankTwo.Points.RandomPoints.EqualMeans

noncomputable section
namespace RankTwoForms.Congruence.Rows
open GaussianFoundations Maass Lattices Planes Points Filter Topology MeasureTheory Passage
open GaussianFoundations.Motives (Qbar)
open Weight (IsLimit isLimit_ultralimit)
variable {τ : Scale} {L : Lin} [World L] [Sheaves L] [Places L] {W : AllFields τ L} {Y : Rules W} {F : Far W} {𝒰 : F.I → Ultrafilter ℝ}

namespace Passage

def rounded (p : RayPrime) (z : Lattices.Lat × ℕ × ℕ) : G × Qbar := (net p z.1 * ofInt (.upper z.2.1 * .fricke), intEmb p.gen / (intEmb auxMu * (z.2.1 - z.2.2)))

theorem apply_crossing {μ : F.I → Weight (Lattices.Lat × ℕ × ℕ)} {w} (l : IsLimit F.𝒰 μ w)
    (h : ∀ i A, MeasurableSet A → (μ i).prob A ≤ (classLaw (F.p i)).prob A + 3 / F.p i) {Φ : _ → ℝ} (m : Measurable fun z => Φ (F.data Y z)) (b : Bdd Φ) :
    (w fun z => Φ (F.data Y fun i => crossing (F.p i) (z i).1 (z i).2.1 (z i).2.2)) =
      Weight.ulim F.𝒰 (fun i => (classLaw (F.p i)).map (rounded (F.p i))) fun z => Φ (F.data Y z) := by
  have t := F.tendsto_real.const_div_atTop 3
  refine (w.congr_ae ?_ (b.comp _) (b.comp _)).trans ((l.map fun i => rounded (F.p i)).apply_eq (isLimit_ultralimit ..)
    (fun ε e => (t.eventually_le_const e).mono fun i k A => (h i (rounded (F.p i) ⁻¹' A) ?_).trans (add_le_add le_rfl k)) m (b.comp _))
  · have e p (R : ℝ) : (classLaw p).prob {z | R < altitude z.1} = (Weight.ofMeasure volume).prob {Λ | R < altitude Λ} :=
      congrArg (·.prob {Λ | R < altitude Λ}) (Weight.prod_fst _ ((slopes p).prod (slopes p)))
    have k := squeeze_zero (fun _ => Weight.prob_nonneg ..) (fun i => e .. ▸ h i {z | F.p i < altitude z.1} (by measurability))
      (add_zero (0 : ℝ) ▸ (tendsto_prob_altitude.comp F.tendsto_real).add t)
    filter_upwards [(l.ae_iff (p := fun i z => ¬F.p i < altitude z.1)).2 (by simpa only [not_not] using k)] with z s
    refine congrArg Φ (F.data_eq_of_tendsto Y (nhds_one_basis.tendsto_right_iff.2 fun ε e => ?_) fun _ => rfl)
    filter_upwards [s, (tendsto_one_div_add_atTop_nhds_zero_nat.comp F.tendsto).eventually_le_const e] with i s l
    simpa [rounded, crossing, rowBasis, mul_assoc] using ((net_spec _ _).resolve_right fun n => s n.2).le.trans l
  exact measurableSet_setOfPred.2 <| measurable_from_prod_countable_left fun a =>
    ((net (F.p i)).map fun B => (B * ofInt (.upper a.1 * .fricke), (intEmb (F.p i).gen / (intEmb auxMu * (a.1 - a.2)) : Qbar)) ∈ A).measurable

end Passage

namespace Passes
variable (P : Passes Y F 𝒰) {w : Weight (F.I → G)}
include P

theorem ae_data_eq (l : IsLimit F.𝒰 (fun i => mean (𝒰 i)) w) : ∀ᶠ g in w.ae, F.data Y (F.ofBasis g) = F.data Y fun i => cross (F.p i) (g i) := by
  obtain ⟨D, d⟩ := exists_dense_members
  let p (a : (ℕ × ℕ) × ℕ) (i g) := passError Y (D a.1.1) a.1.2 (F.p i) (F.v i) g ≤ 1 / (a.2 + 1)
  refine (l.ae_forall (p := fun a g => ∀ᶠ i in F.𝒰, p a i (g i)) (fun a => Loeb.measurableSet F.𝒰 (p a)) fun a => (l.ae_iff (p := p a)).2 ?_).mono fun g k =>
    Prod.ext (F.plane_congr (.of_forall fun i => ?_)) ?_
  · simp only [p, not_le]
    exact squeeze_zero (by simp) (fun i => Weight.prob_gt_le _ (fun _ => (passError_mem ..).1) Nat.one_div_pos_of_nat)
      (zero_div (1 / (a.2 + 1) : ℝ) ▸ (P.tendsto _ _).div_const _)
  · simp only [mk_fromLine, cross, crossing, rowBasis, mk_mul_ofInt, mk_basis]; rfl
  refine d.equalizer (F.continuous_value Y _) (F.continuous_value Y _) (funext fun n => (congrFun (F.value_fromLine Y g fun _ => 0) _).trans <|
    F.limit.lim_eq_iff.2 fun θ _ => (tendsto_zero_iff_le (by simp)).2 fun ε e => ?_)
  obtain ⟨N, small⟩ := exists_nat_one_div_lt e
  exact (k ((n, ⌈θ⌉₊), N)).mono fun i k => (monotone_testAt_dist _ _ _ _ (Nat.le_ceil θ)).trans (le_trans k small.le)

theorem isRandom (l : IsLimit F.𝒰 (fun i => mean (𝒰 i)) w) : F.IsRandom Y (w.map F.ofBasis) := by
  have := l.isMean
  have s := isLimit_ultralimit F.𝒰 fun i => slopes (F.p i)
  have k := ((isLimit_ultralimit F.𝒰 fun _ => .ofMeasure (volume : Measure Lattices.Lat)).map₂ (s.map₂ s fun _ => Prod.mk) fun i Λ a => (Λ, a.1 % F.p i, a.2))
  refine ⟨inferInstance, fun Φ m b => (w.congr_ae ((P.ae_data_eq l).mono fun _ => congrArg Φ) (b.comp _) (b.comp _)).trans <|
    (apply_crossing (l.map fun i => classOf (F.p i)) (fun i A a => ?_) m b).trans <|
      (apply_crossing k (fun _ _ _ => le_add_of_nonneg_right (by positivity)) m b).symm.trans ?_⟩
  · exact sub_le_iff_le_add'.1 (le_of_abs_le (abs_mean_classOf (P.le i) (F.p i) (measurable_one.indicator a) fun _ => by unfold Set.indicator; split <;> simp))
  refine F.lattice.congr fun Λ => F.slope.congr fun y => F.slope.congr_ae ((F.ae_slope_ne y).mono fun x n => congrArg Φ ?_) (b.comp _) (b.comp _)
  refine Prod.ext (F.plane_congr (.of_forall fun i => by simp only [Far.point, crossing, rowBasis, mk_mul_ofInt])) (F.value_eq_of_near Y fun m h k => ?_)
  filter_upwards [n, F.tendsto_cofinite.eventually (eventually_far_le m)] with i n l using (near_crossing_mod n l).mono k.le

end Passes
end RankTwoForms.Congruence.Rows
