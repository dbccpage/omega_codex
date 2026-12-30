import Gln.Results.AllFields.Constituents.Products

set_option autoImplicit false

namespace SectionsAndComplements.Close.Gs
open AutomorphicComparison (Rp GLv ParabolicInducedSpace IsSubquotientRep)
open AutomorphicRepresentationsGL.Ld (pull gm_gm)
open InducedModule InducedModule.Lang

theorem st_subquotient : St_subquotient := fun S K _ _ r m h π v τ g k _ σ π' c hc E s => by
  have Q := LocalLanglandsCorrespondence.recs.locP S
  have P := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.rc_of LocalCoefficients.wlf (AutomorphicRepresentationsGL.Lc.isRec Q.ht (WeilDeligneDictionary.ptOf σ v))
  have d : LocalHarmonicAnalysis.BernsteinZelevinskyTheory.Dat (AutomorphicRepresentationsGL.rec' (WeilDeligneDictionary.ptOf σ v)) (blks h) (fun i => pull c (locR π h v i)) (List.ofFn fun i => (π' i).par (WeilDeligneDictionary.ptOf σ v)) :=
    ⟨fun i => E.1.good (good_R h i), congrArg List.ofFn (funext (rec_R h S hc E))⟩
  rw [← List.sum_ofFn (f := fun i => (π' i).par (WeilDeligneDictionary.ptOf σ v))] at s
  have q := ZelevinskyInduction.main P Q.gk LocalCoefficients.wlf (LocalCoefficients.wlf.psi.std _).2 (fun a ha => ⟨by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
    have : Nonempty (Fin (m i)) := ⟨⟨0, h i⟩⟩
    obtain ⟨y, hy⟩ := (π i).exists_unitary
    have N := near (v := v) S (h i) (hc i) (x := -y) (by rwa [AutomorphicRepComparison.HasDeterminantExponent, neg_neg])
    exact fun a ha b hb => no_prec (N a ha) (N b hb) le_rfl, LocalHarmonicAnalysis.BernsteinZelevinskyTheory.ne0 (d.pos P a ha)⟩) s
  have back : ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Rp (GLv ι v)), pull c.symm (pull c ρ) = ρ := fun ρ =>
    congrArg (Rp.mk ρ.Y) (MonoidHom.ext fun g => congrArg ρ.π (gm_gm g))
  have move : ∀ a b, a = locR π h v → b = τ → IsSubquotientRep (ParabolicInducedSpace (blks h) a 0) b → IsSubquotientRep (localInducedModule π h v) τ := by rintro _ _ rfl rfl; exact id
  exact move _ _ (funext fun i => back _) (back τ) (subquotient_induced_pullback E.1.symm (q.any P (E.1.good g) d))

end SectionsAndComplements.Close.Gs
