import Gln.GaussianModel.Foundations.Motives.Reductions.Layer
import Gln.GaussianModel.Foundations.Motives.Ramps.Defs
import Gln.GaussianModel.Foundations.Motives.Ramps.Limit

noncomputable section
namespace GaussianFoundations.Motives.Values
open Set GaussianFoundations.Flag RampLaws
variable {L : Lin} [World L] [Sheaves L] [Places L]

structure IsRampSubspaceMap (v : L.Place) (a B : ℝ) (ρ : L.SubspaceFlag → (Loc v (2 * B * a)).Sub Unit) : Prop where
  le {y : L.SubspaceFlag} {N} : y.LawSupportedIn (Icc (-B) B) → (∀ τ ∈ Icc (-B) B, N ≤ redAt v _ (y τ) ⊔ twistAt v _ ((B - τ) * a)) → N ≤ ρ y
  on {y : L.SubspaceFlag} {A} : y.In (On A ·) → On A (ρ y)
  response {y : L.SubspaceFlag} (V) : y.LawSupportedIn (Icc (-B) B) → response v a y (ind V) = B * (2 * rk (ρ y ⊓ redAt v _ V) - rk V)
  dist_le {y z : L.SubspaceFlag} : y.LawSupportedIn (Icc (-B) B) → z.LawSupportedIn (Icc (-B) B) → 2 * B * dist (ρ y) (ρ z) ≤ rampDist₁ v a y z

theorem exists_ramps (v : L.Place) {a B : ℝ} (p : 0 < a) (q : 0 < B) : ∃ ρ, IsRampSubspaceMap v a B ρ := by
  have n : 0 < 2 * B * a := by positivity
  refine ⟨fun y => RampLaws.rampFlag v _ a y 0, fun {y N} s l => (le_ramp_iff_forall_le_sup v).2 fun τ => ?_, fun o => RampLaws.ramp_in_on_of_in_on n p o 0, fun V s => ?_, fun s t => ?_⟩
  · rw [RampLaws.base_apply n p, show a * (0 - τ) + 2 * B * a / 2 = (B - τ) * a by ring]
    rcases le_total τ (-B) with h | h
    · simp [lawSupportedIn_Ici_iff.1 (s.mono fun _ k => h.trans k.1)]
    rcases le_total τ B with k | k
    exacts [l τ ⟨h, k⟩, by simp [twistAt_eq_top n (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 k) p.le)]]
  · rw [mul_right_comm 2 B a]; exact response_ind_eq_lenIn_ramp v p q s V
  · rw [mul_right_comm 2 B a]; exact (rampDist₁_eq v p q s t).ge

end GaussianFoundations.Motives.Values
