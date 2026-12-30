import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.RationalFrames
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.FlatField.GridSubfield
import Gln.GaussianModel.SteinbergForms.Canonical.RationalModel.Cox.Main
import Gln.GaussianModel.SteinbergForms.Crossing.Vectors.RationalModels
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Main

noncomputable section

namespace SteinbergForms.Sections.Mapping

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filling Canonical.Model Canonical.Model.Ultra

variable [SteinbergRankThree.Datum] {K Ω : Lin} [Tensor K] [ValuedField K] [HasRationals K] {n q : ℕ} [n.AtLeastTwo] [NeZero q] {G : DimGroup} [Tensor Ω] [Complete Ω] {P : Type}
  [MulAction G P] {V : Variety Ω G P} {F : V.Ground} {Y : Fibre n K} {Z : Y.Pt → Bool} {μ : Mapping G Y} {W : ValuedPow (Filter.hyperfilter ℕ) 1 K} {v : SteinbergRankThree.Limit.Scaled W}
  {S : Set Site} {A : Acting S q Y Z} {D : SubField K} {k : SubField W.K} {R : Rationals (ultra Y v).toFibre}

omit [HasRationals K] in
theorem contains {E : Lin} [Tensor E] [Complete E] [IsRich E] {c : SitedFieldEmbedding E K} (μ : Mapping G Y) (g : Canonical.Model.Good c D) (p : HasPoints D) (l : μ.var.const ≤ D) :
    μ.φ.Contains D c.range :=
  ⟨⟨⟨g.le, c.rich_range, g.leOfRange, fun _ _ _ _ => red_sup_const g.trivialValuation⟩, g.scalar⟩, l, fun _ _ m => p μ.var.toGround l _ m _ _⟩

theorem Over.hasModels_of (o : μ.Over F) (has : Y.HasScheme Z q) (plain : A.IsPlain) (lim : Canonical.Model.IsLimit D W k) (sees : R.Sees ((ultra Y v).side fun _ => Z))
    (congr : ∀ {f g}, f ∈ R.ring → f =ᶠ[(ultra Y v).gauss.mean.ae] g → g ∈ R.ring) (bases : R.HasBases k)
    (spans : ∀ T ∈ μ.var.frames, Disjoint Y.sites T.sites → ∀ ψ, μ.V.Fits T ψ →
      R.Spans T.sites fun w => W.diag one_pos (Cover.mixed Y μ.φ.pt (wt n w) T ψ)) : o.HasModels D.incl W A := by
  intro U R L β w ℓ room three wide long slim
  have := plain.countable
  have fits : V.Fits (ℓ.T L) (β (L + 1)) := ⟨F.subset (ℓ.mem L), (slim _).1.1, fun a => by simp; linarith [(slim (L + 1)).1.2 a, (ℓ.width_mem L a).1]⟩
  refine ⟨(A.gauge.exists_plain plain.scalar _).elim fun _ h => h.2.2.mono h.2.1, fun {V} c d sub => ?_⟩
  obtain ⟨S', U', A', _, rat, off, ⟨J⟩⟩ := A.exists_joined (j' := (W.diag one_pos).compPartialFieldEmb _) has sees plain (height_standard _) (o.isMixed A ℓ room three wide long slim)
    (fun _ => rfl) c d
  obtain ⟨H, h, far, g, g', int, inv, forms, rels⟩ := bases.isRational (w := w) (rel := fun D => W.diag one_pos (Cover.mixed Y μ.φ.pt D (o.frame (ℓ.T L)) (β (L + 1)))) lim.valued
    (spans _ (o.mem (ℓ.mem L)) (o.sites_eq (ℓ.mem L) ▸ room.off.mono (le_sup_left.trans room.sub) (ℓ.sub L)) _ (o.fits (ℓ.mem L) fits)) A'
    (fun s _ _ e => let ⟨_, m, k⟩ := rat s; congr m ((ultra Y v).gauss.ae_le (Filter.Germ.coe_eq.1 (k.trans e.symm)))) wide.ample c
    (d.mono_left ((sites_limit (ultra Y v)).trans_subset (le_sup_left.trans room.sub)))
  exact ⟨_, _, ⟨J.mono (J.countable.union h) le_sup_left ((off.union_left far).mono_right sub)⟩, off.union_left far, g, g',
    fun a f m => (int a f m).imp_right On.inr, inv, fun a b s m => lim.isLimit (forms a b s m), (lim.isLimit <| rels ·)⟩

end SteinbergForms.Sections.Mapping
