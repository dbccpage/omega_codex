import Gln.GaussianModel.Foundations.Motives.NumberFields.MarkedLine.Main
import Gln.GaussianModel.Foundations.Motives.NumberFields.Embedding.Main
import Gln.GaussianModel.Foundations.Motives.NumberFields.Cover.Main
import Gln.GaussianModel.Foundations.Assembly.RiemannHypothesis

namespace GaussianFoundations.Motives.Fields
open Filter Integers

theorem Base.exists_limit {L₁ : Lin} [World L₁] (B : Base L₁) :
    ∃ (c : ℕ → ℝ) (L₀ : Lin) (_ : World L₀) (_ : ModelUltralimit (.of atTop) (fun _ => L₁) c L₀) (Θ : Integers.Theta L₀),
      ∀ (L : Lin) [World L] [Sheaves L] [Places L] [HasCopies L] (φ : Ext L₀ L), ∃ N : Cover (Θ.map φ.weak) (.prod GalQ), TrueFrobenius N := by
  obtain ⟨b, fast⟩ := eventually_atTop.1 B.eventually_theta
  let c (n : ℕ) : ℝ := (n + 1).factorial * (⌊b n⌋₊ + 1 : ℕ)
  obtain ⟨L₀, _, ⟨Λ⟩⟩ := HasLimits.out _ (fun _ => L₁) c (Ultrafilter.of_le atTop) fun n => by positivity
  obtain ⟨S, Θ, primes, term⟩ := fast c (fun n => (Nat.lt_succ_floor _).le.trans (le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (Nat.factorial_pos _)))) Λ
  refine ⟨c, L₀, _, Λ, Θ, fun L _ _ _ _ φ => exists_cover _ (S.map φ) (fun p => congr(φ.div (($primes).div p))) fun n g ne => ?_⟩
  obtain ⟨_, _, 𝓜, C, charges, ⟨ψ⟩⟩ := B.scaling n
  obtain ⟨A, code, moves⟩ := exists_fieldCode ψ Λ (term · n) (S.divisorDegree_part_pos n) charges (fun _ => ⟨_, rfl⟩) ne
  exact ⟨_, code.map φ, mt φ.eq_iff.1 moves⟩

theorem exists_trueFrobenius : ∃ (L : Lin) (_ : World L) (_ : Sheaves L) (_ : Places L) (_ : Integers.Large L) (Θ : Integers.Theta L)
    (N : Cover Θ (.prod GalQ)), TrueFrobenius N := by
  obtain ⟨_, _, ⟨B⟩⟩ := exists_base
  obtain ⟨_, _, _, Λ, Θ, h⟩ := B.exists_limit
  obtain ⟨L, _, φ, -, large⟩ := GaussianFoundations.Large.exists_large Θ.primes (Λ.hasSwaps_neutral fun _ => B.swaps)
  exact ⟨L, _, inferInstance, inferInstance, large, _, h L φ⟩

instance [GaussianBits] [ChargedBitReadingsExist] : NumberFields where
  out := by
    obtain ⟨_, _, ⟨B⟩⟩ := exists_base
    obtain ⟨_, L₀, _, Λ, Θ, h⟩ := B.exists_limit
    exact ⟨L₀, _, Θ, Λ.hasSwaps_neutral fun _ => B.swaps, fun L _ _ _ _ φ =>
      ⟨ChargedBitReadingsExist.emb φ.toEmb φ.map_perm φ.neutral_iff.2 (ChargedBitReadingsExist.limit Λ.toEquivariantLimit fun _ => B.readings), h L φ⟩⟩

end GaussianFoundations.Motives.Fields
