import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.PieceCentres

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.Scene
open Filter Topology Finset SlopeInstability Plane
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}
  {D : ℝ} (S : Scene k e D) {q : Form (Fin 2 → e.ideal)}

theorem _root_.GaussianFoundations.Points.Construction.Transport.PackedEnsembleMember.sqrt_warmth_add {unit sites} (s : PackedEnsembleMember k e unit sites) (P Q) :
    √(s.warmth (P + Q)) ≤ √(s.warmth P) + √(s.warmth Q) := by
  have this (P Q : Mixture (Dir e s.ω.I)) : (dirs e s.ω.I).mix (P + Q) = (dirs e _).mix P + (dirs e _).mix Q := LinearMap.ext fun g => by simp [Directions.mix]
  have f : s.ω.V.FiniteMeanSquareSlope s.chain := s.finite
  rw [PackedEnsembleMember.warmth, map_add, this]
  exact DegreeData.sqrt_instability_add (f.mix (.map s.dir P)) (f.mix (.map s.dir Q))

theorem _root_.GaussianFoundations.Points.Construction.Transport.PackedEnsembleMember.warmth_zero {unit sites} (s : PackedEnsembleMember k e unit sites) : s.warmth 0 = 0 := by
  rw [PackedEnsembleMember.warmth, map_zero, show (dirs e s.ω.I).mix 0 = 0 from LinearMap.ext fun g => by simp [Directions.mix]]
  exact s.ω.V.instability_zero s.chain

theorem _root_.GaussianFoundations.Points.Construction.Transport.PackedEnsembleMember.warmth_nonneg {unit sites} (s : PackedEnsembleMember k e unit sites) (P) : 0 ≤ s.warmth P :=
  DegreeData.instability_nonneg ((show s.ω.V.FiniteMeanSquareSlope s.chain from s.finite).mix (.map s.dir P))

theorem _root_.GaussianFoundations.Points.Construction.Transport.PackedEnsembleMember.warmth_single {unit sites} (s : PackedEnsembleMember k e unit sites) (t : NNReal) (x) :
    s.warmth (t • .dirac x) = t ^ 2 * s.instability (.inl x) := by
  rw [PackedEnsembleMember.warmth, map_smul, Mixture.map_dirac,
    show (dirs e s.ω.I).mix (t • .dirac (s.dir x)) = (t : ℝ) • (dirs e s.ω.I).ev (s.dir x) from LinearMap.ext fun g => by simp [Directions.mix]]
  exact (s.ω.V.instability_smul s.chain _ t.coe_nonneg).trans (congrArg (_ * s.ω.V.instability s.chain ·) (LinearMap.ext fun _ => rfl))

theorem tendsto_warmth (P) : Tendsto (fun n => ∑ m, S.weight n m * (S.seat n m).warmth P) atTop (𝓝 0) := by
  induction P using Mixture.induction with
  | zero => simp only [PackedEnsembleMember.warmth_zero, mul_zero, sum_const_zero, tendsto_const_nhds]
  | single x t =>
    have h := (S.flat.instability (.inl x)).const_mul ((t : ℝ) ^ 2)
    rw [mul_zero] at h
    refine h.congr fun n => ?_
    rw [S.eval_eq, mul_sum]
    exact sum_congr rfl fun m _ => by rw [PackedEnsembleMember.warmth_single, mul_left_comm]
  | add P Q h h' =>
    have key {w a b z : ℝ} (n : 0 ≤ w) (p : 0 ≤ a) (q : 0 ≤ b) (l : √z ≤ √a + √b) : w * z ≤ 2 * (w * a + w * b) := by
      have : z ≤ 2 * (a + b) := by nlinarith [(Real.sqrt_le_iff.1 l).2, Real.sq_sqrt p, Real.sq_sqrt q, sq_nonneg (√a - √b)]
      nlinarith
    refine squeeze_zero (fun n => sum_nonneg fun m _ => mul_nonneg (NNReal.coe_nonneg _) (PackedEnsembleMember.warmth_nonneg ..)) (fun n => ?_)
      (by simpa only [add_zero, mul_zero] using (h.add h').const_mul 2)
    rw [← sum_add_distrib, mul_sum]
    exact sum_le_sum fun m _ => key (NNReal.coe_nonneg _) (PackedEnsembleMember.warmth_nonneg ..) (PackedEnsembleMember.warmth_nonneg ..) ((S.seat n m).sqrt_warmth_add P Q)

end GaussianFoundations.Points.Construction.Transport.Scene
