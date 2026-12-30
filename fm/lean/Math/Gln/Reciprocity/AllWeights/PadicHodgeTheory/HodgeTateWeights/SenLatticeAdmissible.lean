import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PeriodSheaf.SiteCoefficients
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.PrimitiveComparison.PeriodRingComparison
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.HodgeTateWeights.SenFontaineTheory
import Gln.Reciprocity.AllWeights.PadicHodgeTheory.TateSenTheory.PassageToIntervalRing

set_option maxHeartbeats 200000

noncomputable section

open FontaineMazurTheory.Checks.DeRhamExamples Matrix

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison

variable {p : ℕ} [Fact p.Prime]

theorem adm_of_hasWeights {d : Type} [Fintype d] [DecidableEq d] {ρ : PadicHodge.Γ p →* Matrix d d ℤ_[p]} (cont : Continuous ρ) {i : ℕ}
    (h : ∀ k : ℕ, HasWeights (Finset.Ico (-i : ℤ) k) ((AinfSetting p).lat ρ k)) :
    Adm (action (ℓ := p)) Set.univ fun g => (ρ g).map (algebraMap ℤ_[p] ℚ_[p]) := by
  obtain ⟨j, B⟩ := exists_bridge (AinfSetting p) (fun _ _ => rfl) (fun _ => rfl) rfl
  let ρ' : PadicHodge.Γ p →* Matrix d d ℤ_[p] :=
    ⟨⟨fun g => (ρ g⁻¹)ᵀ, by simp⟩, fun a b => by simp only [_root_.mul_inv_rev, map_mul, transpose_mul]⟩
  have cont' : Continuous ρ' := (cont.comp continuous_inv).matrix_transpose
  have e : (fun g => (ρ' g⁻¹)ᵀ) = ρ := funext fun g => (transpose_transpose _).trans (congrArg ρ (inv_inv g))
  refine (adm_of_isAdmissible (DeRhamLocal.LocMainAux.isAdmissible (deRham_of_kills cont' (i := i) fun k => B.kills (e ▸ h k)))).dual fun g _ => ?_
  change ((ρ g).map _)ᵀ * ((ρ g⁻¹)ᵀ).map _ = 1
  rw [transpose_map, ← transpose_mul, ← Matrix.map_mul, ← map_mul, inv_mul_cancel, map_one, Matrix.map_one _ (map_zero _) (map_one _),
    transpose_one]

end ReciprocityAllWeights.EtaleCohomologyOfVarieties.DeRhamComparison
