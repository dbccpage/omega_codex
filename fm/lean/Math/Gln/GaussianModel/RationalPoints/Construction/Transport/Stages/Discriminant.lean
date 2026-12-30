import Gln.GaussianModel.RationalPoints.Construction.Transport.Stages.PieceCentres
import Gln.GaussianModel.RationalPoints.Construction.Plane.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport.Scene
open Filter Topology Finset SlopeInstability Plane
variable {k : Type} [Field k] [Ground k] [Uncountable k] [CharZero k] {L : Lin} [World L] [Module k L.M] [Scalars k L]
  [Sheaves L] [Places L] {Z : Flow} {c : Curve L Z} [c.Spectral] [c.Equipped k] [c.spectrum.Growth] {e : c.spectrum.N}
  {D : ℝ} (S : Scene k e D) {q : Form (Fin 2 → e.ideal)}

theorem eventually_discr (p : q.PosDef) {ε : ℝ} (pos : 0 < ε) : ∀ᶠ n in atTop, ∀ x v, ∑ m, S.weight n m * (S.seat n m).discr x v ≤ ε * q x * q v := by
  have small := posDef_smul p (Real.sqrt_pos.2 (half_pos pos))
  have form n x : (fun v => ∑ m, S.weight n m * (S.seat n m).disc (.inl x) (.inl v)) ∈ Construction.forms (Fin 2 → e.ideal) := by
    have mean (w : View k e) : (fun v => w.mean ((dirs e _).ch (.inl x) (.inl v))) ∈ Construction.forms (Fin 2 → e.ideal) := by
      convert sum_mem (t := range w.chain.n) fun j _ => Submodule.smul_mem _ (w.chain.rank j) ((w.chern j).1.ch x).2 using 1
      exact funext fun v => by rw [Finset.sum_apply]; rfl
    convert sum_mem (t := univ) fun m _ => Submodule.smul_mem _ (S.weight n m : ℝ) (sub_mem (mean (S.seat n m).toView) (mean (S.seat n m).toView.split)) using 1
    exact funext fun v => by rw [Finset.sum_apply]; rfl
  filter_upwards [eventually_abs_le (f := fun n x v => ∑ m, S.weight n m * (S.seat n m).disc (.inl x) (.inl v))
      (fun n v => by simpa only [View.disc_comm _ (.inl v)] using form n v) form (fun x v => by simpa only [eval_eq] using S.flat.tendsto_disc_inl_inl x v) small,
    eventually_sum_sq (J := fun n => Σ m, (S.seat n m).ω.member.B) (w := fun n j => S.weight n j.1)
      (fun n j => (Plane.pull (S.seat n j.1).L ((S.seat n j.1).ω.member.size j.2)).1) (by simp)
      (fun x => (S.flat.error (.inl x)).congr fun n => by simp only [eval_eq, Fintype.sum_sigma, View.error, mul_sum, sq]; rfl) small] with n disc error x v
  have unit {x v} (a : q x ≤ 1) (b : q v ≤ 1) : (√(ε / 2) • q) x * (√(ε / 2) • q) v ≤ ε / 2 :=
    (mul_mul_mul_comm _ (q x) _ (q v)).trans_le (by rw [Real.mul_self_sqrt (by positivity)]; exact mul_le_of_le_one_right (by positivity) ((mul_le_of_le_one_left (p.nonneg v) a).trans b))
  have error {x} (a : q x ≤ 1) : ∑ m, S.weight n m * (S.seat n m).error (.inl x) (.inl x) ≤ ε / 2 :=
    le_of_eq_of_le (by simp only [Fintype.sum_sigma, View.error, mul_sum, sq]; rfl) ((error x).trans ((sq _).trans_le (unit a a)))
  obtain ⟨a, x, hx, ex, rfl⟩ := exists_eq_smul p x
  obtain ⟨b, v, hv, ev, rfl⟩ := exists_eq_smul p v
  calc _ ≤ a ^ 2 * b ^ 2 * (∑ m, S.weight n m * (S.seat n m).disc (.inl x) (.inl v) +
        2⁻¹ * (∑ m, S.weight n m * (S.seat n m).error (.inl x) (.inl x) + ∑ m, S.weight n m * (S.seat n m).error (.inl v) (.inl v))) := by
        simp only [← sum_add_distrib, mul_sum]
        refine sum_le_sum fun m _ => ?_
        have := sub_le_iff_le_add.1 (le_of_abs_le ((S.seat n m).abs_disc_sub_le (q := a) (r := b) (.probe x) (.probe v)))
        rw [← map_smul, ← map_smul] at this
        exact (mul_le_mul_of_nonneg_left this (S.weight n m).coe_nonneg).trans_eq (by ring)
    _ ≤ a ^ 2 * b ^ 2 * ε := by gcongr; linarith [(le_of_abs_le (disc x v)).trans (unit hx hv), error hx, error hv]
    _ = _ := by rw [ex, ev]; ring

end GaussianFoundations.Points.Construction.Transport.Scene
