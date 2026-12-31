import Gln.GaussianModel.SteinbergRankThree.Line.Theta.ExactValues
import Gln.GaussianModel.SteinbergRankThree.Line.BalancedPatterns.Main
import Gln.GaussianModel.MaassForms.RichFields.MixtureHeight
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.RankTwo.SecondReduction.Orbits.Galois.MergingSites

noncomputable section
namespace SteinbergRankThree.Line.Theta
open GaussianFoundations GaussianFoundations.Galois Maass Maass.Legs Filter MeasureTheory NumberField.mixedEmbedding
open scoped Classical

variable {τ : Scale} {F : Type} [Field F] [NumberField F] {L : Lin} [World L] [HasCopies L]

theorem exists_single {s : Set (L.Sub Unit)} (c : s.Countable) (t : Site) :
    ∃ φ : Emb L L, (∀ X : L.Sub Unit, Neutral X → Neutral (φ X)) ∧ ∀ X ∈ s, On {t} (φ X) := by
  have := c.to_subtype
  obtain ⟨T, n, -, p, h⟩ := RankTwoForms.exists_merge (fun X : s => X.1) Set.countable_empty (Set.notMem_empty t)
  exact ⟨turnEmb p, fun X x => turnEmb_apply (X := X) p ▸ Neutral.turn n x, by simpa [turnEmb_apply] using h⟩

variable (L) in
theorem exists_dial (t : Site) : ∃ u : Dial L, u.sites = {t} := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) := ⟨by simp⟩
  obtain ⟨u, -, l, n, -⟩ := exists_neutral_label (L := L) (volume.restrict (Set.Ioc (0 : ℝ) 1)) Set.countable_empty
  obtain ⟨C, c, gen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := ℝ)
  obtain ⟨φ, k, o⟩ := exists_single ((c.image fun V => u V).union (c.image fun V => u Vᶜ)) t
  exact ⟨⟨u.image φ, l, fun V => k _ (n V), {t}, Set.countable_singleton t,
    Label.in_of_generators _ gen (On.closed _) fun V m => ⟨o _ (.inl ⟨V, m, rfl⟩), o _ (.inr ⟨V, m, rfl⟩)⟩⟩, rfl⟩

instance [Motives.HasReadings L] (𝔩) (𝓦 : Wide τ F L) : Nonempty (Design 𝔩 𝓦) := by
  let g := (Module.finBasis ℝ (mixedSpace F)).equivFunL
  obtain ⟨s, t, ne⟩ := exists_pair_ne Site
  obtain ⟨u, e⟩ := exists_dial L t
  obtain ⟨c, p, k⟩ := SteinbergRankThree.Line.Unstable.out 𝓦 g hasPatterns (On {s}) fun _ f => exists_single f.countable s
  obtain ⟨P, balanced, on, big⟩ := k (c ^ 2 / 2) (by positivity)
  exact ⟨_, g, P, _, balanced, c, p.le, half_lt_self (by positivity), big, {s}, u, by simp [e], Set.countable_singleton s, by simpa [e] using ne, on⟩

end SteinbergRankThree.Line.Theta
