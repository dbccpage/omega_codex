import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Paths
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalProjectors
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalSides
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.IntegralBases.Main
import Gln.GaussianModel.SteinbergForms.Canonical.CoveringMap.ChowWeights

noncomputable section

namespace SteinbergForms.Sections.Mapping

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filling Canonical Canonical.Model Canonical.Model.Ultra Canonical.Model.Const

variable [SteinbergRankThree.Datum] {K Ω : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {G : DimGroup} [Tensor Ω] [Complete Ω] {P : Type}
  [MulAction G P] {V : Variety Ω G P} {F : V.Ground} {Y : Fibre n K} {Z : Y.Pt → Bool} {μ : Sections.Mapping G Y} {W : ValuedPow (Filter.hyperfilter ℕ) 1 K}
  {S : Set Site} {A : Acting S q Y Z} {D k₀ : SubField K} {k : SubField W.K} {σ : PairedFactors.Scales}

theorem Over.hasModels_of_plain (o : μ.Over F) (v : SteinbergRankThree.Limit.Scaled W) (has : Y.HasScheme Z q) (a : A.IsPlain) (lim : Canonical.Model.IsLimit D W k)
    (sep : ∀ p, (Canonical.Labels.exprs μ.V μ.φ.pt).Separates Y.gauss.mean {y | Z y = p}) (h : μ.φ.Contains D k₀) (Φ : Cover.Framed Y μ.V μ.φ.pt) (dim e)
    (plain : Const.Plain (Twigs.of (carries (sides Z) h σ Φ dim e)))
    (unit : ∀ {D : Poles n}, Poles.deg D = 0 → ∃ a ∈ ring (ultra Y v) (nearly (sides Z) h σ), ∃ b, (ultra Y v).Inverse D.div a b) : o.HasModels D.incl W A := by
  have := (constant Y v).hasRationals
  have slow := Twigs.of_slow _ plain.pure fun _ _ _ _ m => PiecewiseExpression.tells Φ dim sep m
  let R := rules (ultra Y v) (N := nearly (sides Z) h σ) slow plain Iff.rfl unit
  let src : PairedFactors.Source (common (sides Z) h σ) := ⟨_, Φ.packs dim e, (plain.pure.at (p := ()) ⟨_, Φ.packs dim e⟩ fun l => (l.2 ()).2).wide (Φ.packs dim e),
    Cover.Framed.target_boxed dim, PiecewiseExpression.tells Φ dim sep, fun c δ p =>
      let ⟨T, m, d⟩ := (Twigs.of (carries (sides Z) h σ Φ dim e)).exists_frame c δ p; ⟨T, d, m ()⟩⟩
  intro _ _ _ _ _
  refine o.hasModels_of (R := R.rationals) has a lim (side_mem h σ _) R.congr
    (src.hasBases (N := nearly (sides Z) h σ) h.toGround le_rfl id (fun m => lim.iff.2 ⟨_, m, rfl⟩) _ le_rfl) fun T m d ψ f => ?_
  have eq y := μ.φ.emb_K (μ.φ.generic y) m ψ
  simpa only [eq] using! spans_emb (R := R) (μ.var.field_K m ψ) T.countable d (fun y => eq y ▸ T.on_K ..) slow plain rfl <| by
    simpa only [eq] using spanning_K (Y := fun _ : ℕ => Y) (fun _ => ⟨μ.framed, μ.width_eq⟩) (fun _ => Φ.algebraic f.mem) (ψ := fun _ => ψ)
      (fun _ => ⟨μ.V.subset_full f.mem, f.small, f.wide⟩) fun _ => le_rfl

end SteinbergForms.Sections.Mapping
