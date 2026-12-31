import Gln.GaussianModel.Foundations.Motives.Ramps.Flags
import Gln.GaussianModel.Foundations.Motives.Reductions.Measurable

noncomputable section
namespace GaussianFoundations.Motives.RampLaws
open GaussianFoundations.Flag MeasureTheory Set Places Filter Topology
variable {L : Lin} [World L] [Sheaves L] [Places L] [Locals L] {Ω : Type} [MeasurableSpace Ω] {v : Ω → L.Place} {N : ℝ} {a c : Ω → ℝ}
  {u u' : ∀ ω, (Loc (v ω) N).SubspaceFlag}

variable (v N) in
def MeasFlag (u : ∀ ω, (Loc (v ω) N).SubspaceFlag) : Prop := ∀ t, Meas v (fun _ => N) fun ω => u ω t

namespace MeasFlag

theorem hat (y : L.SubspaceFlag) : MeasFlag v N fun ω => hat (v ω) N y := fun t => Meas.redAt (y t)
theorem sup (h : MeasFlag v N u) (k : MeasFlag v N u') : MeasFlag v N fun ω => u ω ⊔ u' ω := fun t => (Meas v _).sup (h t) (k t)

theorem add (h : MeasFlag v N u) (k : MeasFlag v N u') : MeasFlag v N fun ω => u ω + u' ω := fun t => by
  obtain ⟨S, s⟩ := (atTop : Filter (Finset ℚ)).exists_seq_tendsto
  refine Meas.of_tendsto (Z := fun n ω => (S n).inf fun x => u ω x ⊔ u' ω (t - x)) (fun n => ?_) fun ω _ => (tendsto_finset_inf_glb _).comp s
  induction S n using Finset.cons_induction with
  | empty => exact (Meas v _).top
  | cons x S _ ih => simp only [Finset.inf_cons]; exact (Meas v _).inf ((Meas v _).sup (h _) (k _)) ih

theorem mid (h : MeasFlag v N u) (k : MeasFlag v N u') : MeasFlag v N fun ω => mid (u ω) (u' ω) := fun t => by
  simpa only [Flag.mid, Flag.smul_apply _ (inv_pos.2 two_pos)] using h.add k _

theorem measFlag_rampFlag_shift (p : 0 < N) (q : ∀ ω, 0 < a ω) (m : Measurable a) (m' : Measurable c) (y : L.SubspaceFlag) :
    MeasFlag v N fun ω => rampFlag (v ω) N (a ω) (y.shift (c ω)) := by
  simp only [RampLaws.rampFlag_shift]; simp only [RampLaws.rampFlag, ← shift_add]
  exact add (fun t => by simp only [shift_apply, base_apply p (q _)]; exact Meas.twistAt (by fun_prop)) (hat y)

theorem measFlag_rampFlag (p : 0 < N) (q : ∀ ω, 0 < a ω) (m : Measurable a) (y : L.SubspaceFlag) : MeasFlag v N fun ω => rampFlag (v ω) N (a ω) y := by
  simpa using measFlag_rampFlag_shift (v := v) p q m (measurable_const (a := 0)) y

theorem integral (h : MeasFlag v N u) (k : MeasFlag v N u') (m : Measurable v) (p : 0 < N) {f : ℝ × ℝ → ℝ} (c : Measurable f) :
    Measurable fun ω => ∫ x, f x ∂joint (u ω) (u' ω) := by
  have e := (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Ici ℝ)).symm
  have s : IsCountablySpanning (range (Ici : ℝ → _)) :=
    ⟨fun n => Ici (-n), fun _ => mem_range_self _, iUnion_eq_univ_iff.2 fun x => (exists_nat_ge (-x)).imp fun _ => neg_le.1⟩
  refine (c.stronglyMeasurable.integral_kernel (κ := ⟨fun ω => joint (u ω) (u' ω), ?_⟩)).measurable
  refine .measure_of_isPiSystem (generateFrom_eq_prod e e s s).symm (isPiSystem_Ici.prod isPiSystem_Ici) ?_ ?_
  · rintro _ ⟨_, ⟨s, rfl⟩, _, ⟨t, rfl⟩, rfl⟩
    simp only [← ofReal_measureReal (measure_ne_top (joint _ _) _), joint_quadrant]
    exact (Meas.measurable_rk ((Meas v _).inf (h s) (k t)) m measurable_const fun _ => p).ennreal_ofReal
  · simp only [← ofReal_measureReal (measure_ne_top (joint _ _) _), joint_univ]; simp

end MeasFlag

theorem measurable_limit {f : ℝ → Ω → ℝ} {g : Ω → ℝ} (t : ∀ ω, Tendsto (f · ω) atTop (𝓝 (g ω))) (m : ∀ N > 0, Measurable (f N)) : Measurable g :=
  measurable_of_tendsto_metrizable' atTop (fun x => m _ (Real.exp_pos x)) (tendsto_pi_nhds.2 fun ω => (t ω).comp Real.tendsto_exp_atTop)

end GaussianFoundations.Motives.RampLaws
