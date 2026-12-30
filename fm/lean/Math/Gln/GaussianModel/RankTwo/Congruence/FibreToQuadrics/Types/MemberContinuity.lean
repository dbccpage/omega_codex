import Gln.GaussianModel.RankTwo.Points.Legs.Defs

namespace RankTwoForms.Congruence
open GaussianFoundations Maass Lattices Planes Filter Topology Generic

theorem exists_tendsto_turn {I : Type} {𝒰 : Ultrafilter I} {σ : I → LogLeg} (b : ∃ C, ∀ᶠ i in 𝒰, ‖(σ i).2‖ ≤ C) : ∃ t, Tendsto (fun i => (σ i).2) 𝒰 (𝓝 t) :=
  have ⟨C, b⟩ := b
  ((isCompact_closedBall 0 C).ultrafilter_le_nhds' (𝒰.map fun i => (σ i).2) (b.mono fun _ => mem_closedBall_zero_iff.2)).imp fun _ => And.right

theorem continuous_parts : Continuous fun m : Member => (m.g, m.leg) := continuous_induced_dom
theorem continuous_mirror : Continuous Member.mirror :=
  continuous_induced_rng.2 (continuous_parts.fst.prodMk (continuous_pi fun i => (continuous_apply i.rev).comp continuous_parts.snd))
theorem continuous_mul_ofLegs (m : Member) : Continuous fun a : Leg × Leg => m * .ofLegs a.1 a.2 :=
  continuous_induced_rng.2 (.prodMk (continuous_const (y := m.g * 1)) (continuous_pi (Fin.forall_fin_two.2
    ⟨continuous_fst.const_mul (m.leg 0), continuous_snd.const_mul (m.leg 1)⟩)))

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L}

theorem eventually_dist_member (Y : Rules W) (m : Member) {ε : ℝ} (e : 0 < ε) : ∀ᶠ x in 𝓝 (m, m), ∀ P, dist (Y.member P x.1) (Y.member P x.2) ≤ ε := by
  have C := Y.C_pos
  obtain ⟨h, p, eq⟩ : ∃ h > 0, Y.C * h = ε ^ 2 := ⟨ε ^ 2 / Y.C, by positivity, by field_simp⟩
  have : Continuous Member.g := continuous_parts.fst
  have : Continuous Member.leg := continuous_parts.snd
  have small (f : Member × Member → ℝ) (c : Continuous f) (o : f (m, m) = 0) : ∀ᶠ x in 𝓝 (m, m), f x ≤ h := (c.tendsto' _ _ o).eventually_le_const p
  have leg i := small (fun x => ‖x.2.leg i / x.1.leg i‖) (by fun_prop) (by simp)
  filter_upwards [leg 0, leg 1, small (fun x => move (x.2.g * x.1.g⁻¹)) (by fun_prop) (by simp)] with x a b l P
  refine le_of_sq_le_sq (eq ▸ Y.dist_near ?_) e.le
  convert Near.close (P := x.1.problem P) a b l using 1
  ext : 1 <;> simp [← mul_assoc]

end RankTwoForms.Congruence
