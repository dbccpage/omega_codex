import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.PointLaw

noncomputable section
namespace SteinbergForms.Descent.Points
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Filter Topology MeasureTheory Set Lin.Sub
open Spectrum hiding label
open RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality hiding isModule member label_image law_map IsPoint exists_compact image_support isPoint

variable {N L M M' : Lin} [Tensor N] [Tensor L] [Tensor M] [Tensor M'] (A : SitedFieldEmbedding N (MatrixExtension L)) (g : SitedFieldEmbedding L M) (ρ : SitedFieldEmbedding M M') {ι : Type} [Finite ι]
variable [Complete L] [IsRich L]

theorem isModule : (members A g).IsModule (MatrixExtension.scalar M) := imitationsAreModules _ _ _ _ _ (g.rich_range.packings.mono le_top) (FlatExt.refl M).flatExt_scalar_comp

theorem member (X : N.Sub ι) : Spectrum.Member (members A g) ((MatrixExtension.map g).comp A X) :=
  ⟨_, .inr (toFin X), 1, (Finite.equivFin ι).symm, by simp [reindex_toFin]⟩

variable [Complete M] [Complete M']

theorem label_image : (label A g).image (MatrixExtension.map ρ).toEmb = (label A (ρ.comp g)).map _ (measurable_below ρ) := by
  have h := isModule A (ρ.comp g); have k := Spectrum.isModule h
  have m (n a) : MatrixExtension.map ρ (members A g n a) = members A (ρ.comp g) n (a.map (ρ ·) id) := by cases a <;> simp; simp [MatrixExtension.map_apply]
  refine (spectral.image (MatrixExtension.map ρ) (Spectrum.isModule (isModule A g)) member_self
    ⟨k.1, (g.rich_range.packings.mono le_top), fun X => by simpa using k.scalar (ρ X)⟩ fun n a => m n a ▸ member_self ..).trans (Label.ext fun W w => ?_)
  rw [Label.map_apply _ w]
  refine .trans (congrArg (Label.event · W) (?_ : spec _ _ = _)) (spec_rename h _ w).symm
  obtain ⟨Z, _, _, σ, j, B, e, b, s, f, -⟩ := exists_model h
  rw [show (MatrixExtension.map ρ).comp (MatrixExtension.scalar M) = (MatrixExtension.scalar M').comp ρ by ext1; simp]
  simp only [m, ← b, ← e]
  exact (spec_eq (i := j.comp ρ) ⟨(g.rich_range.packings.mono le_top), fun _ => s.free _⟩ (fun _ _ => f ..) σ).trans (spec_eq s (fun _ _ => f ..) σ).symm

theorem law_map : (label A (ρ.comp g)).law.map (below ρ) = (label A g).law := (congrArg Label.law (label_image A g ρ)).symm

def IsPoint (t : TypeOverField M (ElementIndices N)) : Prop := ∃ (E : Extension M) (σ : SitedFieldEmbedding N E.Ω), typeOver E.j (.ofEmb σ.toEmb) = t ∧
  ∀ (ι : Type) [Finite ι] (X : N.Sub ι), (∀ Y, A X = MatrixExtension.scalar L Y → σ X = E.j (g Y)) ∧
    ∀ Θ Y, IsPacking Θ → turn (MatrixExtension.scalar L Θ) (A X) = A Y → turn (E.j (g Θ)) (σ X) ≤ σ Y

theorem exists_compact : ∃ C, IsCompact C ∧ (∀ t ∈ C, IsPoint A g t) ∧ ∀ W, MeasurableSet W → C ⊆ W → W ∈ ae (label A g).law := by
  have k := Spectrum.isModule (isModule A g)
  obtain ⟨Z, _, _, σ, j, r, e, s, -, inv, f, q, real⟩ := exists_submodules k
  have b (n a) := f (member_self n a)
  refine ⟨_, isCompact_range (continuous_typeAt s b), forall_mem_range.2 fun x => ?_, fun W w l => ?_⟩
  swap; · rw [label, q member_self, label_eq s b]; exact (mem_ae_map_iff (measurable_typeAt s b).aemeasurable w).2 (univ_mem' fun x => l ⟨x, rfl⟩)
  obtain ⟨Ω, _, _, φ, h⟩ := exists_at s x
  obtain ⟨i, hi⟩ := exists_fEmb_of_point (real h.1) _ k.scalar
  obtain ⟨τ, hτ⟩ := exists_fEmb_of_point (real h.1) _ (member A g)
  replace inv {ι : Type} [Finite ι] {X : (MatrixExtension M).Sub ι} (m : Spectrum.Member (members A g) X) := inv (tight_of_member k.1 m)
  have rj {ι : Type} [Finite ι] (X : M.Sub ι) : r (MatrixExtension.scalar M X) = j X := σ.eq_iff.1 ((inv (k.scalar X)).trans (fEmb_congr e X).symm)
  refine ⟨⟨Ω, i⟩, τ, .trans (congrArg Family.type ?_) (isTypeAt s b x h.1 h.eq), fun ι _ X => ⟨fun Y e => by simp [hi, hτ, e], fun Θ Y p y => ?_⟩⟩
  · funext n x; cases x <;> simp [hi, hτ]
  rw [hi, hτ, hτ, rj]
  refine (good_turn s h.1 (p.hom g.toHom) (f (member ..))).trans (φ.mono (σ.eq_iff.1 ?_).le)
  rw [map_turn, inv (member ..), inv (member ..)]
  simp [← y, show σ (j _) = _ from fEmb_congr e (g Θ)]

instance instBoxedSigmaNatTermPlusElementIndicesLawTypeOverFieldLabel_stein : Boxed (label A g).law := ⟨fun e => let ⟨_, _, p, h⟩ := exists_compact A g
  ⟨0, e.1, h _ (measurable_pi_apply e measurableSet_Icc) fun t m => by obtain ⟨_, _, rfl, -⟩ := p t m; exact Family.type_mem_box _ e trivial⟩⟩

theorem image_support : below ρ '' (label A (ρ.comp g)).law.support = (label A g).law.support := by
  rw [← law_map A g ρ, support_map (by fun_prop) (by fun_prop)]

variable {A g} in
theorem isPoint {t} (h : t ∈ (label A g).law.support) : IsPoint A g t := by
  obtain ⟨C, c, p, a⟩ := exists_compact A g
  refine p t (by_contra fun n => ?_)
  obtain ⟨V, v, w, l⟩ := IsMeasurablyGenerated.exists_measurable_subset (c.isClosed.compl_mem_nhds n)
  exact clusterPt_iff_frequently.1 (mem_support.1 h) V v (a _ w.compl fun _ c v => l v c)

end SteinbergForms.Descent.Points
