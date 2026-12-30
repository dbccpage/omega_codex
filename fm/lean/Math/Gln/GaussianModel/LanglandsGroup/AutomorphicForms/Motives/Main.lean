import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Motives.Representation
import Gln.GaussianModel.LanglandsGroup.AutomorphicForms.Statement

namespace LanglandsGroupTheory
open GaussianFoundations Filter

variable {τ : Maass.Scale} {L : Lin} [World L] {W : Maass.AllFields τ L} {E : Type} [Field E] [NumberField E] {α : Ideles.Place E → Multiset ℂ}

theorem represents_motive [CountablyMany] [Integers.Large L] [Motives.HasReadings L] (G : RayClassTheory.Ground W) : Statement.IsMotive α → Represents G.Θ α := by
  rintro ⟨k, _, e, ℓ, _, S, ι, U, w, weight, h⟩
  refine Motivic.represents G e U fun w' weight' => ?_
  filter_upwards [h, (SteinbergRankThree.tendsto_primeUnder e.toRingHom).eventually S.eventually_goodAt] with v h good σ frob
  refine (h _ σ rfl frob).trans (Multiset.map_congr rfl fun z m => ?_)
  have := (weight _ σ good frob z m).symm.trans (weight' _ σ good frob z m)
  rw [show SlidingFunctions.normOf _ = _ from Motivic.pnorm_under_equiv (v := v) e] at this
  exact congrArg (fun r : ℝ => z / r) this

open SlidingFunctions SlidingFunctions.Systems in
theorem exists_isMotive {k : IntermediateField ℚ Motives.Qbar} [NumberField k] {ℓ : ℕ} [Fact ℓ.Prime] {S : System k ℓ} {ι} (U : Motive S ι) {w}
    (weight : U.HasWeight w) :
    letI P (α : Ideles.Place k → Multiset ℂ) := ∀ᶠ v in cofinite, ∀ σ, IsFrobAt v σ →
      α v = (U.ρ σ).charpoly.roots.map (· / (((v.asIdeal.absNorm : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ))
    (∃ α, P α) ∧ ∀ α, P α → Statement.IsMotive α := by
  refine ⟨⟨fun v => (U.ρ (frobAt v)).charpoly.roots.map (· / (((v.asIdeal.absNorm : ℝ) ^ ((w : ℝ) / 2) : ℝ) : ℂ)),
    S.eventually_goodAt.mono fun v good σ frob => congrArg _ ?_⟩, fun α h => ⟨k, ‹_›, .refl k, ℓ, ‹_›, S, ι, U, w, weight, h.mono fun v h 𝔭 σ e => ?_⟩⟩
  · rw [← eigen_char, ← eigen_char]
    exact eigen_congr ((((System.goodAt_iff.1 good).isGood ι).of_mem (S.isChar ι) U.char_mem).frobAt_pow U.isMotive.isChar.mem_classes
      (Ideals.isFrobAt_frobAt v) frob)
  · obtain rfl : 𝔭 = v := IsDedekindDomain.HeightOneSpectrum.ext e
    exact h σ

end LanglandsGroupTheory
