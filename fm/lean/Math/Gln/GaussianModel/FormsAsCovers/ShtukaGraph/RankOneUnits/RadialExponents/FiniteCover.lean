import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.RankOneUnits.RadialExponents.FrobeniusSplitPrimes

namespace FormsAsCovers.Graph.Base
open GaussianFoundations GaussianFoundations.Galois Grand
open GaussianFoundations.Motives.Fields (layer)

theorem exists_legCover (L : Lin) [World L] [Arith L] (n : ℕ) [HasField n] [Graph.IsGauss (Fld n)] :
    ∃ (Z : GaussianFoundations.Flow) (N : Integers.Cover (thetaCode L) Z), Z.Lie ∧ Finite Z.ker ∧ N.field = legField L n := by
  obtain ⟨k, j, e⟩ := exists_layer n
  let S : Subgroup Gal(layer k/ℚ) := fixingSubgroup _ (Set.range j)
  have mem {f} : f ∈ S ↔ Keeps j f := by simp [S, mem_fixingSubgroup_iff, Keeps, -Subtype.forall]
  have : S.Normal := ⟨fun f m g => mem.2 fun c =>
    (congrArg g ((keeps_laws j).1 (f * g⁻¹) g⁻¹ (by simp only [← mem, mul_mem_cancel_left m]) c)).trans (g.apply_symm_apply _)⟩
  have : DiscreteTopology (_ ⧸ S) := QuotientGroup.discreteTopology (isOpen_discrete _)
  obtain ⟨F, E, m, -⟩ := (Conjugates.galExt L k).quotient (QuotientGroup.mk' S) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective S)
  obtain ⟨Z, N, iso, lie, rfl, -⟩ := Integers.exists_lie_cover (thetaCode L) E ⟨{1}, by simp, fun _ l => eq_bot_iff.2 l⟩
  have key f : f ∈ S ↔ _ := inv_mem_iff.symm.trans (mem.trans (keeps_iff (L := L) e))
  refine ⟨Z, N, lie, .of_equiv _ iso.toEquiv, ?_⟩
  ext ι _ X; simp only [m, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  exact ⟨fun h => ((Conjugates.galExt L k).facts (Integers.rich (thetaCode L).constants_le)).intermediate (intField_le_legField L n) (le_field e) h.1
    fun f z => h.2 f ((key f).2 z), fun z => ⟨le_field e z, fun f h => (key f).1 h _ _ z⟩⟩

end FormsAsCovers.Graph.Base
