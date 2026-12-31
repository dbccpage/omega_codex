import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.LocalLanglandsUniquenessStatement
import Gln.Reciprocity.RegularWeight.PadicGroups.LocalLanglands.HenniartEpsilonFactors

set_option backward.isDefEq.respectTransparency false

theorem ReciprocityAllWeights.correspondenceIsUnique : ReciprocityAllWeights.CorrespondenceIsUnique := fun x r r' h h' ι _ _ ρ good =>
  have e := (Fintype.equivFin ι).symm
  (LocalCorrespondence.SupercuspidalReciprocityUniqueness.reciprocity_reindex h e good).symm.trans
    (((LocalCorrespondence.henniart_first_aux_statement x).1 _ _ ((LocalCorrespondence.henniart_first_aux_statement x).2 r h) ((LocalCorrespondence.henniart_first_aux_statement x).2 r' h') _ (AutomorphicRepresentationsGL.reidx e ρ) (AutomorphicRepresentationsGL.Lc.good_reidx e good)).trans (LocalCorrespondence.SupercuspidalReciprocityUniqueness.reciprocity_reindex h' e good))

theorem ReciprocityAllWeights.eq_rec' (r : ∀ x : WeilDeligneTheory.Pt, AutomorphicRepresentationsGL.RecFun x) (h : AutomorphicRepresentationsGL.IsRecs r) (x : WeilDeligneTheory.Pt) (ι : Type) [Fintype ι] [DecidableEq ι]
    (ρ : AutomorphicComparison.Rp (AutomorphicComparison.GLv ι x.v)) (good : ρ.Good) : r x ι ρ = AutomorphicRepresentationsGL.rec' x ι ρ :=
  ReciprocityAllWeights.correspondenceIsUnique x _ _ (h.1 x) ((Classical.epsilon_spec (p := AutomorphicRepresentationsGL.IsRecs) ⟨r, h⟩).1 x) ι ρ good
