import Gln.GaussianModel.Ramanujan.Labels.Mixtures.Main
import Gln.GaussianModel.Ramanujan.Labels.States.Main
import Gln.GaussianModel.Ramanujan.Labels.Symbols.Existence
import Gln.GaussianModel.Ramanujan.Labels.Digits.Main

namespace RamanujanBound.Labels

open MeasureTheory

theorem exists_stateLabel {p : ℕ} [Fact p.Prime] (F : Fld p) [IsGaussian F.L] (k : Type) [Field k] [Algebra (ZMod p) k] [Algebra.IsAlgebraic (ZMod p) k]
    (Γ : Type) {Ω : Type} [Group Γ] [Countable Γ] [MulAction Γ Ω] [MeasurableSpace Ω] [IsAdelic Γ Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [SMulInvariantMeasure Γ Ω μ] : ∃ F' ≥ F, Nonempty (StateLabel F' k Γ μ) := by
  classical
  obtain ⟨c, apart⟩ := IsAdelic.out (Γ := Γ) (Ω := Ω)
  suffices h : Nonempty (Tower F.L Γ μ) from ⟨_, F.le_ultrapower _, h.some.stateLabel k⟩
  refine exists_tower fun T D meas ε pos => ?_
  obtain ⟨N, big, small⟩ := ((Filter.eventually_ge_atTop 6).and ((tendsto_const_div_atTop_nhds_zero_nat (6 : ℝ)).eventually_le_const pos)).exists
  have : 0 < Real.log (1 + 1 / N) := Real.log_pos (lt_add_of_pos_right _ (by positivity))
  obtain ⟨κ, Y, _, _, J, P, ψ, ψ', g, m, h, cells, room⟩ := (hasLogarithmicTests_of_adelic_action F.L c apart μ).exists_densities c.measurable c.cocycle (T.mem_insert_self 1) meas
    (δ := min (1 / N) (1 / N * Real.log (1 + 1 / N) / 3)) (by positivity)
  obtain ⟨n, n0, t, ρ, σ, V⟩ := h.exists_levels (N := N) (by positivity) (by grw [min_le_right]; linarith) (by positivity)
  choose π layer using fun i : Fin n => exists_layer (ρ (i + 1)) (ρ i)
  refine (V.stage h layer (by positivity) (by gcongr; simpa) (min_le_left ..) cells (room.trans ?_)).map (·.mono (T.subset_insert 1) (by rwa [mul_one_div]))
  simp [mul_assoc]; exact le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 n0)

end RamanujanBound.Labels
