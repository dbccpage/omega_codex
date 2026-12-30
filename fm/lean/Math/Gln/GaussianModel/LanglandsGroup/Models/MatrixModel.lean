import Gln.GaussianModel.LanglandsGroup.Models.Defs
import Gln.GaussianModel.LanglandsGroup.Models.Copies
import Gln.GaussianModel.LanglandsGroup.Models.Scale.CodesOfRescaling
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.Realisation.ReadingsChargedBits
import Gln.GaussianModel.SteinbergRankThree.ConstantExtension.SmallField.HardSeparating
import Gln.GaussianModel.SteinbergRankThree.Labels.AmbientField.Origin

namespace LanglandsGroupTheory
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers GaussianFoundations.Motives Maass Filter
open SteinbergRankThree (Origin)

variable {L L' : Lin} [World L] [World L']

theorem HasCopy.separating (h : HasCopy (constants L) L') (s : Maass.HardSubspace₂.Separating (Neutral : Class L)) : Maass.HardSubspace₂.Separating (Neutral : Class L') := by
  obtain ⟨j, n⟩ := h
  refine SteinbergRankThree.Constants.Small.separating_of_moved s fun X x => ⟨j X, n x, fun κ _ g => ?_⟩
  obtain ⟨Y, rfl⟩ := (constants L).exists_incl x
  exact (SteinbergRankThree.Constants.Small.moved_emb j.toSitedFieldEmbedding.toEmb Y g).trans (SteinbergRankThree.Constants.Small.moved_emb (constants L).incl.toEmb Y g).symm

theorem equipped_origin (O : Origin) : Equipped O.L := ⟨⟨_, ⟨O.W⟩⟩, O.readings, O.separating⟩

theorem exists_equipped : ∃ (L : Lin) (_ : World L), Integers.Large L ∧ Nonempty (Integers.Theta L) ∧ Equipped L :=
  have ⟨O⟩ : Nonempty Origin := inferInstance
  ⟨O.L, _, O.isLarge, ⟨O.codes.Θ⟩, equipped_origin O⟩

namespace Equipped

theorem map (h : Equipped L) (φ : Ext L L') : Equipped L' :=
  ⟨h.matrices.imp fun _ => .map (·.map φ), ChargedBitReadingsExist.emb φ.toEmb φ.map_perm φ.neutral_iff.2 h.readings,
    (hasCopy_ext φ).separating h.separating⟩

theorem exists_origin (h : Equipped L) (swaps : (Neutral : Class L).HasSwaps) : ∃ O : Origin, HasCopy (constants L) O.L := by
  obtain ⟨_, ⟨W₀⟩⟩ := h.matrices
  obtain ⟨M, _, ψ, -, large⟩ := largeExtensions.exists_large L W₀.splitting.toPrimeDivisors swaps
  obtain ⟨⟨τ, ⟨W⟩⟩, readings, sep⟩ := h.map ψ
  obtain ⟨e, L₀, _, Λ, dvd, ⟨G⟩⟩ := AnyScale.exists_ground W (SteinbergRankThree.Isogeny.World.hasCharges M)
  obtain ⟨L₁, _, φ, -, _⟩ := largeExtensions.exists_large L₀ G.Θ.primes (Λ.hasSwaps_neutral fun _ => large.swaps)
  have := ChargedBitReadingsExist.emb φ.toEmb φ.map_perm φ.neutral_iff.2 (ChargedBitReadingsExist.limit Λ.toEquivariantLimit fun _ => readings)
  have copy := (HasCopy.limit Λ fun _ => hasCopy_self M).trans (hasCopy_ext φ)
  exact ⟨⟨_, L₁, _, G.map φ, copy.separating sep, fun n => Scale.eventually_stretch.2 (Nat.hyperfilter_le_atTop <|
    (eventually_ge_atTop (n : ℕ)).mono fun m l => .of_forall fun _ => ((Nat.dvd_factorial n.2 (l.trans m.le_succ)).trans (dvd m)).mul_right _)⟩,
    (hasCopy_ext ψ).trans copy⟩

end Equipped

end LanglandsGroupTheory
