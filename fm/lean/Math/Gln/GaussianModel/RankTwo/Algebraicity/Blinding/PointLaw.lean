import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.Defs
import Gln.GaussianModel.RankTwo.Algebraicity.Blinding.MeasureSupport

noncomputable section
namespace RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Nullstellensatz Maass Filter Topology MeasureTheory Set Spectrum Lin.Sub

variable {N L M M' : Lin} [Tensor N] [Tensor L] [Tensor M] [Tensor M'] (A : SitedFieldEmbedding N (MatrixExtension L)) (g : SitedFieldEmbedding L M) (ρ : SitedFieldEmbedding M M') {ι : Type} [Finite ι]

theorem good_turn {Z : Lin} [Sited Z] {i : SitedFieldEmbedding M Z} (s : Scalars i) {φ : Lax Z M'} (h : Good φ) {Θ} (p : IsPacking Θ) {X : Z.Sub ι} (x : Free X) :
    turn (φ (i Θ)) (φ X) ≤ φ (turn (i Θ) X) := by
  obtain ⟨j, -, e⟩ := s.good h
  have b : packBase Θ = ⊤ := rk_eq_card.1 (by simp [p.rk_base])
  have a := p.along ι
  have dom : (packAlong ι Θ).map .fst = ⊤ := by simp [a.map_fst, b]
  have inj : packAlong ι Θ ⊓ .ker .fst = ⊥ := le_bot_iff.1 fun x ⟨m, z⟩ => by
    rw [← Sum.elim_comp_inl_inr x] at m ⊢
    replace z : x ∘ Sum.inl = 0 := by simpa using! z
    simp [z, (a.zero_iff m).1 z]
  replace x : Free (X.left Unit) := by
    rw [show X.left Unit = X.reindex (Equiv.prodPUnit ι).symm by ext; simp [Unique.forall_iff]]
    exact fun _ _ _ d => by rw [rk_reindex_tens, x (indep_of_reindex d), rk_reindex]
  have along {Y : Lin} (f : Hom M Y) : packAlong ι (f Θ) = f (packAlong ι Θ) := by simp
  rw [← e, turn, turn, along, along, ← Lax.map_left]
  generalize packAlong ι Θ = Φ at dom inj; generalize X.left Unit = X at x
  have onto {Y : Lin} (f : Hom M Y) (X) : (f Φ ⊓ .comap .fst X).map .fst = X := by rw [map_inf_comap, ← f.map_map, dom]; simp
  replace inj {Y : Lin} (f : Hom M Y) : f Φ ⊓ .ker .fst = ⊥ := by simpa using congr(f $inj)
  have r {Y : Lin} [Ranked Y] (f : Hom M Y) (X) : rk (f Φ ⊓ .comap .fst X) = rk X := by
    conv_rhs => rw [← onto f X]
    symm; exact rk_map_eq fun _ m z => (inj f).le ⟨m.1, z⟩
  have free : Free (i Φ ⊓ X.comap .fst) := free_of_indep₂ X (i Φ) fun _ _ Y d d' => by
    rw [← rk_map_tens (s.free Φ) (by simpa using s.free (Φ.map .fst)) (inj _) inf_le_left d', onto, r, x d]
  have l : φ (i Φ ⊓ X.comap .fst) ≤ j Φ ⊓ (φ X).comap .fst := le_inf ((φ.mono inf_le_left).trans (e Φ).ge) (φ.le_comap inf_le_right)
  rw [pack, ← eq_of_le_of_rk_le l (by rw [h.rk_eq free, r, r, h.rk_eq x])]; exact φ.map_le ..

abbrev members : Family (SumIndex (ElementIndices M) (ElementIndices N)) (MatrixExtension M) := (Family.ofEmb (MatrixExtension.scalar M).toEmb).join (.ofEmb ((MatrixExtension.map g).comp A).toEmb)

@[fun_prop] theorem measurable_below : Measurable (below (N := N) g) := measurable_rename _

variable [IsRich M] [IsRich M']

theorem isModule : (members A g).IsModule (MatrixExtension.scalar M) := imitationsAreModules _ _ _ _ _ IsRich.out.packings (FlatExt.refl M).flatExt_scalar_comp

theorem member (X : N.Sub ι) : Spectrum.Member (members A g) ((MatrixExtension.map g).comp A X) :=
  ⟨_, .inr (toFin X), 1, (Finite.equivFin ι).symm, by simp [reindex_toFin]⟩

variable [Complete M] [Complete M']

theorem label_image : (label A g).image (MatrixExtension.map ρ).toEmb = (label A (ρ.comp g)).map _ (measurable_below ρ) := by
  have h := isModule A (ρ.comp g); have k := Spectrum.isModule h
  have m (n a) : MatrixExtension.map ρ (members A g n a) = members A (ρ.comp g) n (a.map (ρ ·) id) := by cases a <;> simp; simp [MatrixExtension.map_apply]
  refine (spectral.image (MatrixExtension.map ρ) (Spectrum.isModule (isModule A g)) member_self
    ⟨k.1, IsRich.out.packings, fun X => by simpa using k.scalar (ρ X)⟩ fun n a => m n a ▸ member_self ..).trans (Label.ext fun W w => ?_)
  rw [Label.map_apply _ w]
  refine .trans (congrArg (Label.event · W) (?_ : spec _ _ = _)) (spec_rename h _ w).symm
  obtain ⟨Z, _, _, σ, j, B, e, b, s, f, -⟩ := exists_model h
  rw [show (MatrixExtension.map ρ).comp (MatrixExtension.scalar M) = (MatrixExtension.scalar M').comp ρ by ext1; simp]
  simp only [m, ← b, ← e]
  exact (spec_eq (i := j.comp ρ) ⟨IsRich.out.packings, fun _ => s.free _⟩ (fun _ _ => f ..) σ).trans (spec_eq s (fun _ _ => f ..) σ).symm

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

instance : Boxed (label A g).law := ⟨fun e => let ⟨_, _, p, h⟩ := exists_compact A g
  ⟨0, e.1, h _ (measurable_pi_apply e measurableSet_Icc) fun t m => by obtain ⟨_, _, rfl, -⟩ := p t m; exact Family.type_mem_box _ e trivial⟩⟩

theorem image_support : below ρ '' (label A (ρ.comp g)).law.support = (label A g).law.support := by
  rw [← law_map A g ρ, support_map (by fun_prop) (by fun_prop)]

variable {A g} in
theorem isPoint {t} (h : t ∈ (label A g).law.support) : IsPoint A g t := by
  obtain ⟨C, c, p, a⟩ := exists_compact A g
  refine p t (by_contra fun n => ?_)
  obtain ⟨V, v, w, l⟩ := IsMeasurablyGenerated.exists_measurable_subset (c.isClosed.compl_mem_nhds n)
  exact clusterPt_iff_frequently.1 (mem_support.1 h) V v (a _ w.compl fun _ c v => l v c)

end RankTwoForms.Algebraicity₂.BlindNearClassOrthogonality
