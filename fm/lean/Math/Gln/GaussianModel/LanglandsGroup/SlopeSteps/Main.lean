import Gln.GaussianModel.LanglandsGroup.IntermediateStatements
import Gln.GaussianModel.LanglandsGroup.SlopeSteps.Subbundles
import Gln.GaussianModel.LanglandsGroup.SlopeSteps.SlopeLowerBound
import Gln.GaussianModel.LanglandsGroup.SlopeSteps.TwistingSubbundles
import Gln.GaussianModel.LanglandsGroup.SlopeSteps.Twist
import Gln.GaussianModel.Foundations.CodesAndCurves.Rigidity.RankEstimatesPrice

namespace LanglandsGroupTheory.Steps
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter
open SteinbergRankThree (SmallField)
open SteinbergRankThree.Constants (KeepsHeights)

variable {L : Lin} [World L] {Θ : Integers.Theta L} {Z : Flow}

theorem prices (D : PrimeDivisors L Nat.Primes) : Rules.SmoothingHypothesisPrice L :=
  Probe.Separate.prices ⟨D.div_nonneg, fun _ _ n => by simp [D.div_inf n]⟩ D.divisorDegree_div

theorem frequently_scales [Integers.Large L] (N : Cover Θ Z) : ∃ᶠ 𝔾 : SmallField N in atTop, 𝔾.field.toClass.HasSteps ∧
    ∀ᶠ 𝔽 : SmallField N in atTop, ∃ le : 𝔾.field ≤ 𝔽.field,
      ∀ ⦃L' : Lin⦄ [World L'] (j : PartialFieldEmb 𝔽.field L'), PrimeDivisors L' Nat.Primes → KeepsHeights j → Rigid.Scales (j.restrict le).toPartialRankEmbedding 1 := by
  refine ((frequently_hasSteps N).and_eventually (eventually_top N)).mono fun 𝔾 ⟨steps, top⟩ => ⟨steps, ?_⟩
  filter_upwards [eventually_ge_atTop 𝔾, eventually_hasJets 𝔾] with 𝔽 le jets
  exact ⟨le, fun L' _ j D k => KeepsBounds.scales
    ⟨steps, top, fun _ _ _ x => k (le x), fun b p H => high_of_hasJets (j := j) k (prices D) (le b) p (jets b p H)⟩ 𝔾.packings⟩

instance keepsSteps : KeepsSteps where
  out {_ _ _ _ _ N} 𝔼 _ := by
    obtain ⟨𝔾, ge, steps, all⟩ := frequently_atTop.1 (frequently_scales N) 𝔼
    exact all.mono fun 𝔽 ⟨le, h⟩ => ⟨fun _ _ _ _ y' y s a => le (steps s (ge y') (ge y) a),
      fun H _ _ _ _ y' y s a => by simpa using (h H.emb H.Θ.primes H.heights).step_eq (ge y') (ge y) s steps one_pos a⟩
  bdl {_ _ _ _ _ N} 𝔼 := by
    obtain ⟨𝔾, ⟨-, all⟩, bdl⟩ := ((frequently_scales N).and_eventually (eventually_bundle_of_image 𝔼)).exists
    exact all.mono fun 𝔽 ⟨le, h⟩ H => bdl _ (h H.emb H.Θ.primes H.heights)

end LanglandsGroupTheory.Steps
