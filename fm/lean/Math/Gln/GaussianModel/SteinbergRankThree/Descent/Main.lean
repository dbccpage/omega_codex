import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.LiftToCover
import Gln.GaussianModel.SteinbergRankThree.Descent.AlgebraicClasses.WildToFlat
import Gln.GaussianModel.SteinbergRankThree.Descent.Recurrence.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.WildClass.Trees.FullFrames

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter Descent Constants.Small

variable [Datum] [Isogeny.Tate] {σ : Scale} {L K : Lin} [World L] [Tensor K] [RankTwoForms.ValuedField K] [AdicField σ K] {Θ : Integers.Theta L} {Z : Flow}
  {N : Cover Θ Z} {𝔽 : SmallField N} {W : Weil Z} {ξ : SitedFieldEmbedding 𝔽.field.lin K} {D : Isogeny.TwistData₂ K (Fin 2) Unit}

theorem Model.descended (𝓜 : Model W 𝔽.action) (flat : IsFlat 𝔽) (hard : RankTwoForms.Hybrid.Strong 𝔽.field.lin)
    (lifts : ∀ ⦃k K : Lin⦄ [Tensor k] [Complete k] [IsRich k] [Tensor K] (𝓔 : Enlargement 𝔽 k K), Lifts 𝓔.act W (W.artin embE))
    (lam : 𝓜.base.LaminationFrames ξ) (standard : D.IsStandard) (f : SteinbergForm) : Nonempty (𝓜.Descended f) := by
  have top : Tendsto (fun n : ℕ => (n : ℝ)) (hyperfilter ℕ) atTop := tendsto_natCast_atTop_atTop.mono_left Nat.hyperfilter_le_atTop
  obtain ⟨v, type, F, _, _, _, j, adic, κ, n, recurs⟩ := Picard.Wild.exists_wild f standard lam.label
  obtain ⟨B, adic, exact⟩ := lam.exists_exact adic recurs
    (fun T m g => ⟨lam.frames_eq ▸ lam.S.move_mem (lam.frames_eq ▸ m.1) g, by simp [m.2]⟩)
    (by simpa only [lam.frames_eq, Set.mem_ofPred_eq, and_assoc] using Lam.exists_full K)
  obtain ⟨y, ne, true, typed⟩ := type.exists_class n (exact _ _ top)
  obtain ⟨S, eigen⟩ := type.eigen
  obtain ⟨C, _, _, 𝓔, point⟩ := flat.exists_enlargement (B.base.compPartialFieldEmb 𝔽.field.toLin)
  have := flat.isRich_of_base 𝓔
  obtain ⟨e, values⟩ := flat.exists_values point (𝒰 := hyperfilter ℕ) (z := fun n => Z.real n) <|
    (tendsto_comap_iff.2 (by simpa [Function.comp_def] using top.mono_right (atTop_le_cocompact (α := ℝ)))).mono_right
      (comap_cocompact_le (f := Z.pos) (by fun_prop))
  have comm : e.comp 𝓔.baseFieldEmbedding = far 𝔽.action B.base (hyperfilter ℕ) (↑) := SitedFieldEmbedding.ext fun _ _ X =>
    (values.old (𝔽.field.range_incl.le (SitedFieldEmbedding.range_self ..))).trans (by rw [far_apply]; rfl)
  obtain ⟨𝓜', x, -⟩ := 𝓜.exists_over 𝓔.baseFieldEmbedding (.id Z) Function.surjective_id (fun _ => rfl) 𝓔.act 𝓔.act_baseFieldEmbedding
  obtain ⟨Φ, pointed⟩ := 𝓜'.exists_flow
  obtain ⟨E, fl, y, ne, typed⟩ := pointed.exists_flat (hard.map 𝓔.baseFieldEmbedding)
    (Base.Over.Hom.toOver (B := x.toOver) (C := 𝓜.base.extend _) ⟨e, comm⟩) (flat.orderedCopies values) ne true typed
  exact 𝓜.descended_of_flat type.occurs 𝓔.baseFieldEmbedding 𝓔.act_baseFieldEmbedding (lifts 𝓔) ((lam.bounded adic eigen top).of_hom ⟨e, comm⟩)
    (N := x.toOver.trans E) ⟨E.base, rfl⟩ fl ((Submodule.ne_bot_iff _).2 ⟨y, typed, ne⟩)

end SteinbergRankThree
