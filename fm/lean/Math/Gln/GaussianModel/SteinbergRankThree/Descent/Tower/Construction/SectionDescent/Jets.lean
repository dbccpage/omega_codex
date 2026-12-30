import Gln.GaussianModel.RankTwo.Multipliers.IdealMultipliers.Jets
import Gln.GaussianModel.SteinbergRankThree.Descent.Tower.Construction.Balls.ErrorCalculus

noncomputable section
namespace RankTwoForms.Label
open GaussianFoundations GaussianFoundations.Galois Maass Lin.Sub Hulls Surf SubsystemClass Filter Topology

variable {K : Ground} {O : Origin₃ K} {B B' : Ball} {u : ℕ → ℕ} {q : ℕ} {l : Fin q → ℕ} {θ ε d : ℝ} {W W' X P : ℕ → Sys (Fun K.k)}

theorem variation_move₃ (o : K.S.V.family.Over W) (o' : K.S.V.family.Over W') (m : ∀ θ > 0, ∀ᶠ n in hyperfilter ℕ, Moved θ (W n) (W' n)) :
    O.variation B u W' ≤ O.variation B u W := le_of_forall_pos_le_add fun θ p => by
  have h := m (θ / 2) (by positivity)
  simp only [Moved, skolem] at h
  obtain ⟨N, A, A', h⟩ := h
  have k := O.variation_le_add B u (N := N) (A := A) (A' := A') ((h.and o).mono fun _ h => by simpa only [h.1.1] using h.2)
    ((h.and o').mono fun _ h => by simpa only [h.1.2.1] using h.2) (h.mono fun _ h => h.2.2)
  rw [O.variation_congr B u (h.mono fun _ h => h.1), O.variation_congr B u (h.mono fun _ h => h.2.1)] at k
  linarith [abs_le.1 k]

end RankTwoForms.Label
