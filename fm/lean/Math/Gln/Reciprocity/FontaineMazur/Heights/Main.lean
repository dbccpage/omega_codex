import Gln.Reciprocity.FontaineMazur.Gaussian.Defs
import Gln.Reciprocity.FontaineMazur.Heights.Basic
import Gln.Reciprocity.FontaineMazur.Heights.WeilFormBound
import Gln.Reciprocity.FontaineMazur.Gaussian.BoxCarries
import Gln.Reciprocity.FontaineMazur.Gaussian.Full

open Finset Filter Topology NumberField Discrete CatZeroCone EuclideanCone ModP FiltrationCone
open scoped NNReal RealInnerProductSpace Matrix
noncomputable section
namespace FontaineMazurTheory.Heights

variable {F : Type} [Field F] [NumberField F] {X : FiltrationCone F} {ι κ Γ Δ : Type} [Fintype ι]
  [Fintype κ] [Finite Γ] [Nonempty Γ] [Finite Δ] [Nonempty Δ]

variable (X) in
theorem sharpHeights {I : 𝓞 F} (sq : (I : F) ^ 2 = -1) : Gaussian.SharpHeights X := by
  intro D step D₀
  have hD := IsLogDivisor.of_compact step.regular D₀ step.hasCompactSupport
  obtain ⟨R, -, zero⟩ := step.hasCompactSupport.exists_pos_le_norm
  have bound := (hD.excessLE X sq).nearHeightLE hD.isDivisor.choose_spec (Real.exp_pos (-R))
    fun μ le => not_not.1 fun ne => by
      obtain ⟨u, rfl, hu⟩ := exists_of_ofLog_ne_zero ne
      exact hu (zero u ((le_neg.1 (Real.exp_le_exp.1 le)).trans (neg_le_abs u)))
  refine (tendsto_natCast_atTop_atTop.atTop_mul_const (Real.log_pos one_lt_two)).frequently
    (bound.mono fun z hz V size => ?_).frequently
  obtain ⟨E, hE, near⟩ := size.exists_box (A := fun i => 2 ^ (z * i.N))
    ⟨fun _ => by positivity, tendsto_const_nhds.congr fun i => by
      have := i.N_pos
      push_cast [Real.log_pow]
      field_simp⟩
  have under := Gaussian.under_count step
  have rep := under.rep X (Gaussian.box E)
  rw [near.zeta_eq under]
  refine rep.heightAtMost ⟨_, rep, fun _ => inferInstance⟩ 1 1 fun ε pos => Gaussian.eventually_stages ?_
  filter_upwards [hz ε pos] with N ⟨M, M₀, hM⟩
  refine ⟨M, M₀, ?_⟩
  rintro i rfl dvd
  have same : Gaussian.atDigits i.N (Gaussian.count D) = digits (⌊i.N * ofLog D ·⌋₊) := by
    rw [Gaussian.atDigits_count step i.N_pos, ← digits_eq]
    congr 1
    funext μ
    by_cases h : 0 < μ <;> simp [Gaussian.digits, ofLog, h, mul_comm]
  simpa [same, Gaussian.Index.unit, Gaussian.digit, Gaussian.box, HeightUpperBound.leastResidue]
    using hM i.m dvd (E i) (hE i)

end FontaineMazurTheory.Heights
