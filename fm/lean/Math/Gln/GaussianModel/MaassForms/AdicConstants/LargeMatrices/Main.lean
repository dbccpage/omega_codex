import Gln.GaussianModel.MaassForms.AdicConstants.LargeMatrices.AllNumberFields
import Gln.GaussianModel.MaassForms.AdicConstants.OneNumberField.Main
import Gln.GaussianModel.MaassForms.AdicConstants.Completion.Defs
import Gln.GaussianModel.Foundations.Motives.NumberFields.Main
import Gln.GaussianModel.Foundations.Motives.Readings.Splitting.Main

noncomputable section
namespace Maass
open Filter GaussianFoundations GaussianFoundations.Motives GaussianFoundations.Motives.Fields GaussianFoundations.Motives.Fields.NumberFieldEmbedding Module
open GaussianFoundations.Theta.Marks (HasCharges)

theorem exists_allFields : ∃ (L : Lin) (_ : World L) (_ : AllFields .factorial L), (Neutral : Class L).HasSwaps ∧ HasReadings L ∧
    ∃ (B : GaussianFoundations.Statement.BitPermutationGraphs L) (C : ℝ), ∀ ξ, TestsBoundedBy.HasKurtosisBound C (B.q ξ) := by
  obtain ⟨C, h⟩ := WideGaussian.out
  choose L _ W B unit kurt swaps read using fun n => h (layer n)
  obtain ⟨L', _, ⟨Λ⟩⟩ := HasLimits.out _ L (fun n => finrank ℚ (layer n)) (Ultrafilter.of_le atTop) fun _ => mod_cast finrank_pos
  obtain ⟨𝔸, -⟩ := AllFields.exists_of_layers Λ W (by simp [unit])
  exact ⟨L', _, 𝔸, Λ.hasSwaps_neutral swaps, ChargedBitReadingsExist.limit Λ.toEquivariantLimit read, limit_bits Λ B kurt⟩

namespace AllFields
variable {L : Lin} [World L]

theorem hasRoots {τ : Scale} (𝔸 : AllFields τ L) : Adic.HasRoots 𝔸.rat := fun q =>
  let ⟨x, h⟩ := IsAlgClosed.exists_eq_mul_self (q : Qbar)
  let ⟨n, m⟩ := exists_mem_layer x
  ⟨layer n, _, _, _, 𝔸.extends_rat (algebraMap _ Qbar) _, ⟨x, m⟩, Subtype.ext h⟩

theorem exists_theta (𝔸 : AllFields .factorial L) (swaps : (Neutral : Class L).HasSwaps) (charges : ∃ C, HasCharges L C) [HasReadings L] :
    ∃ b : ℕ → ℕ+, ∀ {e : ℕ → ℕ+} {𝒰} {L₀ : Lin} [World L₀] (Λ : ModelUltralimit 𝒰 (fun _ => L) (fun n => e n) L₀), (∀ n, b n ∣ e n) →
      ∃ Θ : Integers.Theta L₀, (stretch Λ fun _ => 𝔸).splitting.toPrimeDivisors = Θ.primes ∧
        ∀ (L : Lin) [World L] [Sheaves L] [Places L] [HasCopies L] (φ : Ext L₀ L), ∃ N : Integers.Cover (Θ.map φ.weak) (.prod GalQ), TrueFrobenius N := by
  let B := 𝔸.base (Classical.arbitrary _) swaps charges
  obtain ⟨b, fast⟩ := eventually_atTop.1 B.eventually_theta
  refine ⟨fun n => ⟨(n + 1).factorial * (⌊b n⌋₊ + 1), by positivity⟩, fun {e _ _ _} Λ d => ?_⟩
  replace d n : (n + 1).factorial * (⌊b n⌋₊ + 1) ∣ e n := PNat.dvd_iff.1 (d n)
  obtain ⟨S, Θ, primes, term⟩ := fast (fun n => e n) (fun n => (Nat.lt_succ_floor _).le.trans (Nat.cast_le.2 (Nat.le_of_dvd (e n).2 (dvd_of_mul_left_dvd (d n))))) Λ
  refine ⟨Θ, by rwa [splitting_stretch Λ _ term], fun L _ _ _ _ φ => exists_cover _ (S.map φ) (fun p => congr(φ.div (($primes).div p))) fun n g ne => ?_⟩
  obtain ⟨_, _, _, _, charges, ⟨ψ⟩⟩ := B.scaling n
  obtain ⟨_, code, moves⟩ := exists_fieldCode ψ Λ (term · n) (S.divisorDegree_part_pos n) charges (fun n => (dvd_of_mul_right_dvd (d n)).imp fun _ h => mod_cast h) ne
  exact ⟨_, code.map φ, mt φ.eq_iff.1 moves⟩

end AllFields
end Maass
