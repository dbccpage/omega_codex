import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.Rotations.Limits
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.Rotations.Isotropy
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.NoCompactQuotient
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.KernelProducts
import Gln.GaussianModel.SteinbergForms.Model.RationalFrames.TowerProperties.Isotropy
import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.GroupBalls
import Gln.GaussianModel.SteinbergForms.Frames.ScalarSections.ErrorCorrection
import Gln.GaussianModel.SteinbergForms.HodgeMetric.FiniteDegreeVote.Lamination
import Gln.GaussianModel.SteinbergForms.FactorTheorem.Forms.Main
import Gln.GaussianModel.SteinbergForms.Cycles.LineBundles
import Gln.GaussianModel.SteinbergForms.Cycles.PointAxioms.Lamination
import Gln.GaussianModel.SteinbergForms.Cycles.ScalarSections.SmoothRestriction

namespace SteinbergForms
open GaussianFoundations Maass RankTwoForms Filter Topology
open SteinbergRankThree (AdicField)

structure Variety.Var.HasRules {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var)
    (κ : ℝ) : Prop where
  pos : 0 < κ
  balls : HasBalls G
  corrects : v.Corrects
  wronskians : v.HasWronskians κ
  isotropic : v.Isotropic
  generating : S.Generating
  smooth : S.Smooth
  unique : S.UniqueFrames
  dense : ∃ᶠ x in S.generic, ∃ g : G, g • v.pt = x

namespace Model
variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K]

structure Tower.Obeys {X : Variety K 𝔾 Lam.Point} (Λ : Tower X) : Prop where
  small : Λ.S.nhd ⊆ .range LeafGroup.toTranslationGroup
  forms : Λ.v.toGround.HasForms Gd.finite
  rules (f : OpenHom 𝔾c 𝔾) (n : Λ.S.nhd ⊆ f.range) : (f.range : Set Gd) = .range LeafGroup.toTranslationGroup → (f.var n Λ.v).HasRules (Lam.rate / (m + 1))

variable (K) in
theorem eventually_obeys [HasLabels K] : ∀ᶠ V in (𝓝 (1 : 𝔾)).smallSets, ∀ᶠ b : ℝ in atTop, ∀ X : Variety K 𝔾 Lam.Point,
    X.toFrames = ⟨Lam.frames K, b, V⟩ → ∀ Λ : Tower X, Λ.Obeys := by
  filter_upwards [Scalar.eventually_original K, Lam.eventually_generates K,
    eventually_smallSets_subset.2 (LeafGroup.isOpenEmbedding_groupInclusion.isOpen_range.mem_nhds ⟨1, map_one _⟩)] with V a b small
  filter_upwards [a, b] with b scalars gen X e Λ
  rw [← e] at scalars gen
  have lam : X.frames = Lam.frames K := by rw [e]
  have := Λ.like.smooth (s := .of_scalars scalars); have := Λ.like.generating (s := gen.generating)
  have forms := Λ.hasForms (Lam.hasForms lam)
  refine ⟨by rwa [Λ.like.nhd_eq, e], forms, fun f n r => ?_⟩
  have pos : 0 < Lam.rate / (m + 1) := div_pos Lam.rate_pos (by positivity)
  have corrects := (f.carries n (Λ.carries lam)).corrects
  refine ⟨pos, f.hasBalls, corrects, (f.wronskians n (Λ.wronskians lam)).has corrects pos, f.isotropic n ((Λ.rotates lam).isotropic ⟨1, map_one _⟩) r.ge,
    inferInstance, inferInstance, inferInstance, (f.tendsto_pt_symm _ n).frequently ((Λ.v.dense_orbit forms).mono fun x ⟨u, m, e⟩ => ?_)⟩
  obtain ⟨g, rfl⟩ := r.ge (Set.image_subset_range _ _ m)
  exact ⟨g, e⟩

end Model

end SteinbergForms
