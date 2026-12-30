import Gln.GaussianModel.Ramanujan.Averaging.Coefficients
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Points
import Gln.GaussianModel.Ramanujan.Laminations.Symbols.Main
import Gln.GaussianModel.Ramanujan.Labels.Digits.ApproximateEigenvalues

namespace RamanujanBound.Sign

open MeasureTheory Colours Filter

theorem locallyFinite (k : Type) [Field k] [IsGround k] (p : ℕ) [Fact p.Prime] [CharP k p] : Formal.IsLocallyFinite k p := ⟨fun a => by
  obtain rfl | ne := eq_or_ne a 0
  · exact ⟨1, one_pos, by simp [(Fact.out : p.Prime).ne_zero]⟩
  obtain ⟨i, j, l, e⟩ := (IsGround.finOrder ne).finite_powers.exists_lt_map_eq_of_forall_mem (f := fun n : ℕ => a ^ p ^ n) 
    fun _ => pow_mem (Submonoid.mem_powers a) _
  refine ⟨j - i, by omega, (iterateFrobenius k p i).injective ?_⟩
  rw [iterateFrobenius_def, iterateFrobenius_def, ← pow_mul, ← pow_add, Nat.sub_add_cancel l.le, e]⟩

variable {Γ Ω : Type} [Group Γ] [MeasurableSpace Ω] [MulAction Γ Ω] [MeasurableConstSMul Γ Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
  [SMulInvariantMeasure Γ Ω μ]

def borel : Colours Ω where
  sets := { carrier := {s | MeasurableSet s}, supClosed' := fun _ a _ b => a.union b, infClosed' := fun _ a _ b => a.inter b
            compl_mem' := .compl, bot_mem' := .empty }
  measurable _ := id
  μ := μ

instance : (borel μ).Invariant Γ := ⟨fun γ _ h => MeasurableSet.const_smul h γ, fun γ s _ => measure_smul μ γ s⟩

theorem exists_eigenvector_mean_ne_zero {γ : Γ} {θ : ℂ} (h : ∀ ε > 0, ∃ g : SimpleFunc Ω ℂ, ∀ ω, ‖g ω‖ = 1 ∧ ‖g (γ⁻¹ • ω) - θ * g ω‖ ≤ ε) :
    ∃ g g', (borel μ).rep Γ γ g = θ • g ∧ (borel μ).mean (g * g') ≠ 0 := by
  choose g one near using fun n : ℕ => h (1 / (n + 1)) (by positivity)
  let f : (borel μ).seqs := ⟨(g ·), fun n => IsStep.regulated ⟨(g n).finite_range, (g n).measurableSet_preimage⟩, 1, fun n ω => (one n ω).le⟩
  refine ⟨(borel μ).toCoeff f, (borel μ).toCoeff (starSeq f), ?_, ?_⟩
  · rw [rep_toCoeff, ← map_smul, toCoeff_eq_iff]
    exact fun ε pos => (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (ge_mem_nhds pos)).mono fun n l ω => (near n ω).trans l
  · rw [← map_mul, mean_eq (z := 1) fun n => by simp [f, Complex.mul_conj', one]]; simp

end RamanujanBound.Sign
