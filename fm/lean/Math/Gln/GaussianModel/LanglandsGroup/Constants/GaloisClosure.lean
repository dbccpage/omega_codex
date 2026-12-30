import Gln.GaussianModel.Foundations.Galois.Main
import Gln.GaussianModel.MaassForms.RichFields.SubfieldConstants
import Gln.GaussianModel.MaassForms.RichFields.Subfield

namespace LanglandsGroupTheory.Constants
open GaussianFoundations GaussianFoundations.Galois

variable {Ω Ω' : Lin} [Tensor Ω] [Complete Ω] [Tensor Ω'] [Complete Ω'] {K N F : SubField Ω} {K' N' : SubField Ω'}

omit [Complete Ω] in
theorem le_of_galois (h : IsGaloisExt K N) : K ≤ N := by
  obtain ⟨_, _, _, _, _, _, ⟨E⟩⟩ := h
  exact E.le

theorem range_le_closure (h : IsClosure K' N') (p : K'.HasPackings) (g : IsGaloisExt K N) (rich : K.Rich) (σ : PartialFieldEmb N Ω')
    (l : ∀ (ι : Type) [Finite ι] (X : Ω.Sub ι), K X → K' (σ X)) : σ.range ≤ N' :=
  le_sup_right.trans (h.le ((g.hasRoots rich σ l).isGaloisExt p))

theorem closed_of_closure (h : IsClosure K N) (rich : K.Rich) : IsClosure N N :=
  (isClosure_iff rich ⟨le_of_galois h.1, Ω, _, inferInstance, .id Ω, _, (h.image (.id Ω)).1, le_rfl⟩).2 h

theorem exists_closure_le (h : IsClosure K N) (rich : F.Rich) (l : F ≤ K) : ∃ E ≤ N, IsClosure F E := by
  obtain ⟨Ω', _, _, j, M, m⟩ := exists_closure rich
  obtain ⟨τ, into, e⟩ := h.embeds m.1 (rich.image j) (j.invOn.restrict (j.image_le_range F)) <| (PartialFieldEmb.range_le _).2 <| by
    rintro _ _ _ ⟨X, x, rfl⟩
    exact (congrArg (K ·) (j.invOn_apply (X := X))).mpr (l x)
  have back (ι : Type) [Finite ι] (X : Ω.Sub ι) (x : F X) : τ (j X) = X := (e ⟨X, x, rfl⟩).trans j.invOn_apply
  have g : IsGaloisExt F (F ⊔ τ.range) := (m.1.hasRoots (rich.image j) τ (by
    rintro _ _ _ ⟨X, x, rfl⟩
    exact (congrArg (F ·) (back _ X x)).mpr x)).isGaloisExt rich.packings
  have le := range_le_closure m (rich.image j).packings g rich (j.toPartialFieldEmb _) fun _ _ X x => ⟨X, x, rfl⟩
  have eq : (F ⊔ τ.range).image j = M := le.antisymm (g.le_range _ τ le (fun _ _ _ x => ⟨x, SubField.sup_right (τ.range_self x)⟩) back)
  exact ⟨F ⊔ τ.range, sup_le (l.trans (le_of_galois h.1)) (τ.range_le.2 fun _ _ _ x => (into x).2), .of_image j (by rwa [eq]) rich⟩

theorem closure_range (h : IsClosure K N) (rich : K.Rich) (σ : PartialFieldEmb N Ω') : IsClosure (σ.restrict (le_of_galois h.1)).range σ.range := by
  have e {Ω' : Lin} [Tensor Ω'] (σ : PartialFieldEmb N Ω') {F} (l : F ≤ N) : (F.preimage N.incl).image σ.toSitedFieldEmbedding = (σ.restrict l).range := by
    refine le_antisymm (fun _ _ _ ⟨X, x, e⟩ => ⟨_, x, e⟩) fun _ _ _ ⟨X, x, e⟩ => ?_
    obtain ⟨Y, rfl⟩ := N.exists_incl (l x)
    exact ⟨Y, x, e⟩
  have e' {F} (l : F ≤ N) : (F.preimage N.incl).image N.incl = F := (e (.refl N) l).trans (PartialFieldEmb.range_refl (F := F))
  have := (IsClosure.of_image N.incl (K := K.preimage N.incl) (N := N.preimage N.incl) (by rwa [e' (le_of_galois h.1), e' le_rfl])
    (.of_image N.incl (by rwa [e' (le_of_galois h.1)]))).image σ.toSitedFieldEmbedding
  rwa [e σ (le_of_galois h.1), e σ le_rfl] at this

end LanglandsGroupTheory.Constants
