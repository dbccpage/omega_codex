import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Packing.Invariance
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.UnindexedLinks

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset GaussianFoundations.Flag Filter

theorem recording (Λ α β : Type) [Fintype Λ] [DecidableEq Λ] [Finite α] [Finite β] [Nonempty α] [Nonempty β] {C η : ℝ} (c : 0 < C) (pos : 0 < η) :
    ∃ ε > 0, ∀ K, ∀ᶠ n in atTop, ∀ {L : Lin} [World L] [Halves L], (Neutral : Class L).HasSwaps →
      ∀ {h : HardFlag L C n} {ι : Type} [Finite ι] (Z : Links h ι Λ α β), Z.Simple K ε → Z.fibre.Recorded η := by
  obtain ⟨ε, e, H⟩ := recording_unit (Option Λ) c pos
  refine ⟨ε, e, fun K => (H (K + (1 + Nat.card β))).mono fun n H L _ _ swaps h ι _ Z s G => ?_⟩
  have := Z.index.symm.nonempty
  have o : ∀ᶠ S in Site.large, (∀ π, On S (h.H π)) ∧ ∀ ℓ i j, On S (Z.link ℓ i j) := by simp [eventually_all, eventually_on]
  obtain ⟨S, count, w, o, oF, oG, line, bond⟩ := Site.exists_large <| Z.eventually_within.and <| o.and <| (eventually_on_steps h.F continuous_id).and <|
    (eventually_all.2 fun ρ => eventually_on_steps (G ρ) Between.isometry.continuous).and <|
    s.line.eventually.and (eventually_all.2 fun ℓ => (s.bond ℓ).eventually)
  obtain ⟨P, T, u, apart, d, t, simple⟩ := Z.exists_packer count w
  obtain ⟨E, p, l⟩ := exists_packed P Z.fibre o.1 oF o.2
  exact p.recorded (H swaps E T u (p.sites ▸ apart) d (l ▸ t) (l ▸ simple K ε line bond)) G oG

end GaussianFoundations.Points.Construction.Recording
