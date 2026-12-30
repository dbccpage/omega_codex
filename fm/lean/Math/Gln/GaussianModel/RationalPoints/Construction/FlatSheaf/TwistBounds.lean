import Gln.GaussianModel.RationalPoints.Construction.FlatSheaf.Defs

namespace GaussianFoundations.Points.Construction
open Rules Filter Topology
open Zeros (Spectrum)
variable {Z : Flow} {S : Spectrum Z} {φ : S.N} {m m' : ℝ}

theorem HasDisjointDivisors.mono (h : HasDisjointDivisors φ m) (l : m ≤ m') : HasDisjointDivisors φ m' :=
  h.imp fun _ h => ⟨h.1, fun b => let ⟨d, c, x, y⟩ := h.2 b; ⟨d, c, x.trans l, y.trans l⟩⟩

theorem Room.mono (h : Room φ m) (l : m ≤ m') : Room φ m' := ⟨h.1.mono (by linarith), h.2.mono (by linarith)⟩
theorem Room.neg (h : Room φ m) : Room (-φ) m := ⟨h.2, (neg_neg φ).symm ▸ h.1⟩
theorem Room.nonneg (h : Room φ m) : 0 ≤ m := let ⟨_, _, k⟩ := h.1; by linarith [(k true).1.profile.mass_nonneg, (k true).2.2.1]

private theorem exists_bound {f : S.N → ℝ} (c : ContinuousAt f 0) (h : ∀ t : ℝ, 0 ≤ t → ∀ x, f (t • x) = t * f x) : ∀ᶠ C in atTop, ∀ x, f x ≤ C * ‖x‖ := by
  have z : f 0 = 0 := by simpa using h 0 le_rfl 0
  obtain ⟨δ, p, l⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 (c.tendsto.eventually_le_const (z.trans_lt one_pos))
  filter_upwards [eventually_ge_atTop δ⁻¹] with C g x
  rcases eq_or_ne x 0 with rfl | n; · simp [z]
  have q := norm_pos_iff.2 n
  have := @l ((δ / ‖x‖) • x) (by simp [norm_smul, abs_of_pos p, q.ne'])
  rw [h _ (by positivity), div_mul_eq_mul_div, div_le_one q] at this
  grw [← g]; rwa [le_inv_mul_iff₀ p]

theorem exists_room [S.Growth] (N : Submodule ℝ S.N) [FiniteDimensional ℝ N] : ∃ C > 0, ∀ φ ∈ N, ∀ m, C * ‖φ‖ ≤ m → Room φ m := by
  obtain ⟨D, d, low⟩ := S.exists_lifts_low N 0 one_pos
  obtain ⟨E, e, high⟩ := S.exists_lifts_high N 0 one_pos
  have b {D} (d : S.Lifts N D) := (exists_bound (f := fun x => mass (D x)) (d.converges 0).tendsto_mass fun t p x => by simp only [d.smul x p, mass_smul]).and
    (exists_bound (f := fun x => comass (D x)) (d.converges 0).tendsto_comass fun t p x => by simp only [d.smul x p, comass_smul])
  obtain ⟨C, p, x, y⟩ := ((eventually_gt_atTop 0).and ((b d).and (b e))).exists
  have k (φ) (m : φ ∈ N) : HasDisjointDivisors φ (C * ‖φ‖) := by
    refine ⟨fun b => cond b (E φ) (D φ), funext fun z => ?_, Bool.forall_bool.2 ⟨⟨d.divisor φ, d.classOf m, x.1 φ, x.2 φ⟩, e.divisor φ, e.classOf m, y.1 φ, y.2 φ⟩⟩
    rcases le_total 0 (Z.pos z) with l | l
    · simpa [(low φ).2 z l] using (e.divisor φ).2 z
    · simpa [(high φ).2 z l] using (d.divisor φ).2 z
  exact ⟨8 * C, by positivity, fun φ n m l => ⟨(k φ n).mono (by linarith), (k _ (neg_mem n)).mono (by rw [norm_neg]; linarith)⟩⟩

end GaussianFoundations.Points.Construction
