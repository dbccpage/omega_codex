import Gln.GaussianModel.MaassForms.RemoteFields.Defs
import Gln.GaussianModel.RankTwo.Lattices.DegreeOnePrimes
import Gln.GaussianModel.RankTwo.Square.Functions

noncomputable section

namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Places GaussianFoundations.Integers Filter Topology MeasureTheory Set
open scoped ENNReal

def box : Set LogLeg := Icc 0 2 ×ˢ Metric.closedBall 0 4⁻¹

theorem mem_box {ξ : LogLeg} : ξ ∈ box ↔ ξ.1 ∈ Icc 0 2 ∧ ‖ξ.2‖ ≤ 4⁻¹ := by simp [box]
theorem isCompact_box : IsCompact box := isCompact_Icc.prod (isCompact_closedBall ..)
@[simp, measurability] theorem measurableSet_box : MeasurableSet box := isCompact_box.isClosed.measurableSet
theorem norm_le_of_mem_box {ξ} (m : ξ ∈ box) : ‖ξ‖ ≤ 2 := max_le ((abs_of_nonneg m.1.1).trans_le m.1.2) ((mem_box.1 m).2.trans (by norm_num))

theorem cls_eq_zero {u : LegTurn} (l : ‖u‖ < 1) : u.2 = 0 := funext fun i =>
  Int.abs_lt_one_iff.1 ((Int.cast_lt (R := ℝ)).1 (by simpa [Int.norm_eq_abs] using ((norm_le_pi_norm u.2 i).trans (norm_snd_le u)).trans_lt l))
theorem cls_of_mem_box {ξ} (m : ξ ∈ box) : ξ.2.2 = 0 := cls_eq_zero ((mem_box.1 m).2.trans_lt (by norm_num))

def turnSize : ℝ := max 1 ‖RayClass.lift‖

theorem norm_le_turnSize {u : Fin datum.d → ℝ} (l : ‖u‖ ≤ 1) (c : RayClass) : ‖(u, c.lift)‖ ≤ turnSize := max_le_max l (norm_le_pi_norm RayClass.lift c)

theorem cls_eq_lift (p : RayPrime) : p.cls = p.frob.2.2.lift := congr($(p.lift_frob).2.2).symm

theorem norm_turn_le (p : RayPrime) : ‖p.leg.log.2‖ ≤ turnSize := le_of_eq_of_le (by rw [← cls_eq_lift p]) <| norm_le_turnSize (u := p.leg.log.2.1)
  ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (abs_le.2 (Ico_subset_Icc_self (datum.turn_mem p.out i))).trans (by norm_num)) p.frob.2.2

instance : MeasureSpace Cls := ⟨.count⟩
instance : (volume : Measure Cls).IsAddHaarMeasure :=
  have : (Measure.count : Measure Cls).IsOpenPosMeasure := ⟨fun _ _ n => Measure.count_ne_zero n⟩
  have : IsFiniteMeasureOnCompacts (Measure.count : Measure Cls) := ⟨fun _ k => Measure.count_apply_lt_top.2 k.finite_of_discrete⟩
  show (Measure.count : Measure Cls).IsAddHaarMeasure from ⟨⟩
instance : (volume : Measure LegTurn).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
instance : (volume : Measure LogLeg).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..

theorem volume_box_pos : 0 < volume box := by
  rw [box, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_pos (by simp) (Metric.measure_closedBall_pos _ _ (by norm_num)).ne'

theorem box_eq : box = Icc 0 2 ×ˢ Metric.closedBall 0 4⁻¹ ×ˢ {0} := Subset.antisymm
  (fun _ m => ⟨m.1, le_of_max_le_left (α := ℝ) m.2, cls_of_mem_box m⟩) fun _ m => ⟨m.1, max_le m.2.1 ((dist_le_zero.2 m.2.2).trans (by norm_num))⟩

theorem volume_box_le : volume box ≤ 2 := by
  simp only [box_eq, Measure.volume_eq_prod, Measure.prod_prod]
  refine (mul_le_of_le_one_right' (mul_le_one' ?_ (Measure.count_singleton (0 : Cls)).le)).trans (by simp)
  rw [Real.volume_pi_closedBall _ (by norm_num)]; exact ENNReal.ofReal_le_one.2 (pow_le_one₀ (by norm_num) (by norm_num))

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {ℓ η s P : ℝ} {δ : ℝ≥0∞}

def legs (Θ : Integers.Theta L) (ℓ t : ℝ) : Measure (LogLeg × PrimePlace L) :=
  (volume.prod (window Θ.primes ℓ t)).restrict {y | y.1 - y.2.1.leg.log ∈ box}

@[fun_prop] theorem measurable_leg : Measurable fun x : PrimePlace L => x.1.leg.log :=
  (Measurable.of_discrete (f := fun p : RayPrime => p.leg.log)).comp measurable_fst

theorem measurable_position : Measurable fun y : LogLeg × PrimePlace L => y.1 - y.2.1.leg.log := measurable_fst.sub (measurable_leg.comp measurable_snd)

theorem ae_mem_box : ∀ᵐ y ∂legs Θ ℓ s, y.1 - y.2.1.leg.log ∈ box := ae_restrict_mem (measurable_position measurableSet_box)

variable (Θ) in
theorem Sampling.window_mono {t} {S S' : Set (PrimePlace L)} (l : t ≤ P) (u : P + η ≤ t + ℓ) (h : ∀ x ∈ S, Real.log x.1 ∈ Ico P (P + η) → x ∈ S') :
    window Θ.primes η P S ≤ window Θ.primes ℓ t S' := by
  rw [window_apply, window_apply]
  refine .trans (Finset.sum_le_sum fun p m => ?_) (Finset.sum_le_sum_of_subset fun p m => mem_primesIn.2 (Ico_subset_Ico l u (mem_primesIn.1 m)))
  exact mul_le_mul' le_rfl (measure_mono fun v s => h _ s (mem_primesIn.1 m))

namespace ArithmeticSynthesis

theorem window_le_one (l : ℓ ≤ 1) : window Θ.primes ℓ s ≤ window Θ.primes 1 s := fun _ => Sampling.window_mono Θ le_rfl (by simpa) fun _ m _ => m

theorem legs_le_one (l : ℓ ≤ 1) : legs Θ ℓ s ≤ legs Θ 1 s := Measure.restrict_mono le_rfl (Measure.prod_mono le_rfl (window_le_one l))

theorem legs_le (T : Set LogLeg) (S : Set (PrimePlace L)) :
    legs Θ ℓ s {y | y.1 - y.2.1.leg.log ∈ T ∧ y.2 ∈ S} ≤ volume (box ∩ T) * window Θ.primes ℓ s S := by
  have h := (MeasurePreserving.id (window Θ.primes ℓ s)).skew_product (g := fun x (σ : LogLeg) => σ - x.1.leg.log)
    (measurable_snd.sub (measurable_leg.comp measurable_fst)) (.of_forall fun _ => (measurePreserving_sub_right volume _).map_eq)
  rw [← Measure.prod_prod, legs, Measure.restrict_apply' (by exact measurable_position measurableSet_box)]
  refine le_trans ?_ ((Measure.measurePreserving_swap.comp (h.comp Measure.measurePreserving_swap)).measure_preimage_le _)
  exact measure_mono fun _ m => ⟨⟨m.2, m.1.1⟩, m.1.2⟩

theorem legs_le_window (B : Set (PrimePlace L)) : legs Θ ℓ s {z | z.1 - z.2.1.leg.log ∈ box → z.2 ∈ B} ≤ 2 * window Θ.primes ℓ s B :=
  ((legs_le univ B).trans (by grw [inter_univ, volume_box_le])).trans' (measure_mono_ae (ae_mem_box.mono fun _ m h => ⟨trivial, h m⟩))

theorem mul_le_legs (B : Set (LogLeg × PrimePlace L)) :
    δ * volume {σ | δ ≤ window Θ.primes ℓ s {x | (σ, x) ∈ B ∧ σ - x.1.leg.log ∈ box}} ≤ legs Θ ℓ s B := by
  obtain ⟨H, sub, m, e⟩ := exists_measurable_superset (volume.prod (window Θ.primes ℓ s)) (B ∩ {y | y.1 - y.2.1.leg.log ∈ box})
  grw [legs, ← Measure.le_restrict_apply, ← e, Measure.prod_apply m, ← mul_meas_ge_le_lintegral (measurable_measure_prodMk_left m) δ]
  exact mul_le_mul' le_rfl (measure_mono fun σ (h : δ ≤ _) => h.trans (measure_mono fun _ h => sub h))

end ArithmeticSynthesis
end RankTwoForms.Arithmetic
