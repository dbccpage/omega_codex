import Gln.GaussianModel.LanglandsGroup.Transfer
import Gln.GaussianModel.LanglandsGroup.AmbientFields.Main
import Gln.GaussianModel.LanglandsGroup.Germs.LipschitzPath
import Gln.GaussianModel.LanglandsGroup.Germs.FieldOfGerms
import Gln.GaussianModel.LanglandsGroup.Constants.Closure

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Maass Filter SteinbergRankThree.Constants.Small Germs
open SteinbergRankThree (SmallField)

theorem Germs.closed {L k K : Lin} [World L] [HasCopies L] [Tensor k] [Complete k] [IsRich k] [Tensor K] [Complete K] {Θ : Integers.Theta L} {Z : Flow}
    {N : Cover Θ Z} {𝔽 : SmallField N} (flat : IsFlat 𝔽) (large : Constants.Interpolates 𝔽) (𝓔 : Enlargement 𝔽 k K) {H : Host 𝔽} {i : SitedFieldEmbedding K H.L}
    (h : ∀ ⦃ι : Type⦄ [Finite ι], (∀ X : k.Sub ι, Neutral (i (𝓔.const X))) ∧ ∀ X : L.Sub ι, H.emb X = i (𝓔.old X))
    (all : H.N.field = constants H.L ⊔ H.emb.range) (closed : IsClosure (⊤ : SubField k) ⊤) : IsClosure (⊤ : SubField K) ⊤ := by
  let j := i.comp 𝓔.const
  have lo : H.emb.range ⊓ constants H.L ≤ j.range := fun ι _ X ⟨m, n⟩ => by
    obtain ⟨X, x, rfl⟩ := H.emb.range_apply.1 m
    have fix z : N.act z X = X := (H.contains.onto z).elim fun u e =>
      (H.emb.eq_iff (𝔽.act_mem z x) x).1 (by rw [← e, ← H.contains.act u x, H.N.act.const u n])
    rw [(@h ι _).2, 𝓔.eq_const_base x (Constants.neutral_of_compact (𝔽.le x) isCompact_singleton fun _ => fix _)]; exact j.range_self _
  obtain ⟨c, -, a, b⟩ := (large.isBase H.contains).exists_closure H.absolute all.le lo (j.range_le.2 fun ι _ => (@h ι _).1) j.rich_range
  obtain rfl : c = j.range := ((closed.image j).le a.1).antisymm (Constants.le_of_galois a.1)
  have e : SubField.image i ⊤ = j.range ⊔ H.emb.range := by
    rw [← 𝓔.generate, SubField.image_sup]
    congr 1 <;> ext ι <;> simp [j, PartialFieldEmb.range_apply, (@h ι _).2]
  exact .of_image i (e ▸ b) ⟨𝓔.const.rich_range.packings.mono le_top, (flat.swaps 𝓔).mono le_top le_rfl⟩

theorem Germs.isClosure {K : Lin} [Tensor K] [Complete K] {F : SubField K} (top : IsClosure (⊤ : SubField K) ⊤) (rich : F.Rich)
    (h : IsGaloisExt F ⊤) : IsClosure F ⊤ := by
  obtain ⟨E, -, e⟩ := Constants.exists_closure_le top rich le_top
  rwa [top_unique (e.le h)] at e

theorem theorem3_of_claims [KeepsPrimes] [KeepsSteps] [HasSteadyGenerators] [NoNewCovers] [CountablyMany] : Statement.FieldOfGerms := by
  intro L _ _ Θ₀ Z N₀ absolute hard
  obtain ⟨Θ, fin, -, same⟩ := exists_finitary Θ₀
  let N := same.cover N₀
  replace absolute : IsAbsolute N := by rw [IsAbsolute, same.field]; exact absolute
  obtain ⟨A, path⟩ := exists_path Θ
  have cont := path.lipschitz.continuous
  obtain ⟨𝔽, host, old, flat, tests, large, ge, le⟩ := ((frequently_exists_hostField_of_enlargement N fin).and_eventually <| (no_new_covers absolute fin hard).and <|
    (eventually_isFlat N).and <| (eventually_hasLimitTypesAtInfinity N).and <| (Constants.eventually_interpolates N fin).and <|
    (eventually_adjoin_le N path.finite Θ.uniformContinuous.continuous fin path.field_eq.ge).and
    (eventually_adjoin_le N fin cont path.finite path.field_eq.le)).exists
  have mem t : 𝔽.field (A t) := large.le (le (SubField.adjoin_self _ A t))
  obtain ⟨ξ, h⟩ := HostFields.exists_point 𝔽
  refine ⟨ξ.range, fun x => ξ (A x), 4, ξ.range_le.2 fun _ _ _ x => (h x).1,
    (SteinbergRankThree.isPart_iff.1 (Worlds.isPart_range 𝔽.isPart ξ)).imp fun _ h => ⟨h.1, h.2.2⟩, fun x => ξ.range_self (mem x),
    .of_dist_le_mul fun s t => (ξ.dist_eq (mem s) (mem t)).trans_le (path.lipschitz.dist_le_mul s t),
    ⟨A, areGerms_self mem (path.act N) tests fun _ _ _ x => (h x).2, path.field_eq.trans same.field, path.act N⟩, fun k _ _ e rich cl => ?_⟩
  have : IsRich k := ⟨rich⟩
  obtain ⟨K, _, complete, 𝓔, base⟩ := flat.exists_enlargement (e.comp ξ fun _ _ _ x => ξ.range_self x)
  obtain ⟨H, i, inside⟩ := host 𝓔
  obtain ⟨E⟩ := nonempty_galExt mem (path.act N) 𝓔 large.toIsCover ge
  have germs := areGerms_enlargement mem (path.act N) flat 𝓔 base
  simp only [PartialFieldEmb.comp_apply] at germs
  exact ⟨K, _, complete, 𝓔.const, fun t => 𝓔.old (A t), germs, isClosure (Germs.closed flat large 𝓔 inside (old H).1 cl)
    ⟨𝓔.const.rich_range.packings.mono le_sup_left, (flat.swaps 𝓔).mono le_sup_left le_top⟩ E.isGaloisExt, ⟨E⟩⟩

end LanglandsGroupTheory
