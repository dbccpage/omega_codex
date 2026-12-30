import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.Filtration
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Cover.Quotient
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Equidistribution.Main
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Generator
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Filtration.SequencesAtInfinity
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.TwistedSequenceApproximation
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Galois.ContactAtMostPlaces
import Gln.Reciprocity.FontaineMazur.Marks.Limit
import Gln.Reciprocity.FontaineMazur.Extension.Position

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {α β σ : Type*} [Countable β] [Countable σ]
  {Γ : β → Type} [∀ b, Group (Γ b)] [∀ b, Fintype (Γ b)] [∀ b, SheetGroup (Γ b)] {law : ∀ b, Cover.FrobeniusLaw (Γ b)}

theorem exists_sheets {Λ' : DepthSpace} {G' : Ground Λ'} (Φ : Passage G G') {K : Type} [Group K] [CompactGroup K]
    {V : Frobenius (P.map Φ.depth) K} (h : V.Generates 𝓠) {A : ℕ → ℝ → G.Sub} (hA : ∀ k, Algebraic P atTop 𝓠 (A k))
    (held : ∀ k, ∃ y : K → ℝ → G'.Sub, V.IsCoverFun y ∧ ∀ u, y 1 u = G'.tensor.left (Φ.family (A k) u))
    {x : ℝ → RealFiltration G.Sub} {x' : ℝ → RealFiltration Φ.G₁.Sub}
    (lim : ∀ u, Φ.limit.FiltLim (fun i => x (u + log (Φ.scales.factor i))) (x' u)) {s c N} {ε : ℝ}
    (near : ∀ᶠ u in atTop, dist (gridFilt s c N (A · u)) (G.tensor.inl (x u)) ≤ ε) :
    ∃ y : K → ℝ → RealFiltration G'.Sub, V.IsCoverFilt y ∧ ∀ u, dist (y 1 u) (G'.tensor.inl (Φ.extension.filt (x' u))) ≤ ε := by
  choose y hy one using held
  obtain ⟨g, hg⟩ := Generator.exists_trans_eq (IndexRelabelling.even.trans IndexRelabelling.even) (f' := IndexRelabelling.even) (c := IndexRelabelling.odd) (by simp; omega)
  refine ⟨_, (Frobenius.IsCoverFilt.grid h hy s c N).map (G'.rename g), fun u => ?_⟩
  have a := (Grid.filtLim Φ.limit (fun k => (hA k).subLim_far Φ.limit u) s c N).dist_le (Φ.limit.tensor.inl (lim u))
    ((tendsto_far_frequency Φ.scales u).eventually near)
  rw [← Φ.extension.dist_filt, ← (G'.rename IndexRelabelling.even).dist_filt, ← (G'.rename g).dist_filt] at a
  refine le_of_eq_of_le (congrArg₂ dist (congrArg _ ?_) (RealFiltration.ext fun t => ?_)) a
  · simp only [gridFilt, one, G'.left_eq, Passage.family, Φ.extension.filt_translate, Φ.extension.filt_smul,
      map_runningSum Φ.extension.isConeEmbedding_filt, Φ.extension.filt_indicator, Embedding.filt_translate, Embedding.filt_smul,
      map_runningSum (G'.rename _).isConeEmbedding_filt, Embedding.filt_indicator]
  · simp only [Φ.extension.filt_inl, Embedding.step_filt, Tensor.step_inl, G'.left_eq, G'.rename_rename_sub, hg]

theorem exists_cover [IsThick 𝓠] [G.SplitPlaces] (base : G.HasBaseCurve P) (W : ∀ b, Cover.Places P (law b))
    (marks : ∀ b, G.HasMarks (W b) (Ici 0)) (split : ∀ b, ∀ᶠ p in 𝓠, (law b).measure p {1}ᶜ = 0)
    (x : α → ℝ → RealFiltration G.Sub) (family : ∀ a, IsFamily (x a)) (b : σ → ℕ → β) (j : ∀ s n, Γ (b s n) → α)
    (fine : ∀ s, IsFineSeq atTop 𝓠 (fun n => W (b s n)) fun n γ => x (j s n γ)) :
    ∃ (Λ' : DepthSpace) (G' : Ground Λ') (φ : DepthHom Λ Λ') (x' : α → ℝ → RealFiltration G'.Sub),
      Follows G x G' φ x' ∧ G'.HasBaseCurve (P.map φ) ∧
      ∃ (K : Type) (_ : Group K) (_ : CompactGroup K) (V : Frobenius (P.map φ) K), V.IsExactCover G' 𝓠 ∧
        (∀ b, ∃ f : K →* Γ b, V.IsOver G' ((W b).map φ) f) ∧
        ∀ s, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∃ γ, ∃ y : K → ℝ → RealFiltration G'.Sub, V.IsCoverFilt y ∧
          ∀ u, dist (y 1 u) (G'.tensor.inl (x' (j s n γ) u)) ≤ ε := by
  obtain ⟨Λ₁, D, G₁, ⟨L⟩⟩ := Scales.far.exists_limit fun _ => G
  have later := L.backports_of_isFar
  have := later.splitPlaces
  have base₁ := base.hasBaseCurve_of_isIteratedLimit later
  have marks₁ (b) : G₁.HasMarks ((W b).map D.hom) (Ici 0) := (marks b).hasMarks_of_iteratedLimit later
  choose x₁ family₁ lim₁ using fun a => (family a).exists_far L
  have : Nonempty {A : ℝ → G₁.Sub // Algebraic (P.map D.hom) atTop 𝓠 A} := ⟨_, .bot⟩
  have late (s : σ) (m : ℕ) : ∀ᶠ n in atTop, ∃ A : ℕ → {A : ℝ → G₁.Sub // Algebraic (P.map D.hom) atTop 𝓠 A}, ∃ γ r c N,
      ∀ᶠ u in atTop, dist (gridFilt r c N fun k => (A k).1 u) (G₁.tensor.inl (x₁ (j s n γ) u)) ≤ 1 / (m + 1) :=
    (((fine s).of_filtLim L fun n γ => lim₁ _).exists_algebraic base₁ (fun _ => marks₁ _) (fun _ => split _)
      (fun _ _ => family₁ _) (show (0 : ℝ) < 1 / (m + 1) by positivity)).mono fun n ⟨γ, r, c, N, A, hA, near⟩ =>
      ⟨fun k => ⟨A k, hA k⟩, γ, r, c, N, near⟩
  choose A near using fun s m => (late s m).choice
  choose B hB above using fun b => exists_isOver base₁ (marks₁ b) (split b)
  obtain ⟨Λ', G', Φ, base', K, _, _, V, cover, held⟩ := exists_cover_of_algebraic base₁
    (Sum.elim (fun i : σ × ℕ × ℕ × ℕ => A i.1 i.2.1 i.2.2.1 i.2.2.2) fun i : Σ b, ℕ × Γ b => ⟨_, hB i.1 i.2.1 i.2.2⟩)
  choose x₂ _ lim₂ using fun a => (family₁ a).exists_far Φ.limit
  refine ⟨Λ', G', Φ.depth.comp D.hom, _, ((Follows.first inferInstance L lim₁).far Φ.isFar Φ.limit lim₂).extend Φ.extension, base',
    K, _, _, V, cover, fun b => above b Φ V cover fun m γ => held (.inr ⟨b, m, γ⟩), fun s ε pos => ?_⟩
  obtain ⟨m, small⟩ := exists_nat_one_div_lt pos
  exact (near s m).mono fun n ⟨γ, r, c, N, near⟩ => ⟨γ, exists_sheets Φ cover.1 (fun k => (A s m n k).2)
    (fun k => held (.inl (s, m, n, k))) (lim₂ _) (near.mono fun _ h => h.trans small.le)⟩

end FontaineMazurTheory.Monodromy
