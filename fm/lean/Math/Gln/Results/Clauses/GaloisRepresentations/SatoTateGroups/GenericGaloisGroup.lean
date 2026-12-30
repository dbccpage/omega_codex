import Gln.Results.Clauses.GaloisRepresentations.SatoTateGroups.Steps
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ShapiroLemma
import Gln.Reciprocity.LocalLanglands.WeilGroups.FrobeniusElements
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.ModuloCentre
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.LanglandsGroupUniqueness.Main

set_option autoImplicit false

noncomputable section

open NumberField Filter Topology Function
open GeneralLinearForms.Unique (Cpt Wreath)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)

theorem Generic.wreath {A B : Type} [Group A] [TopologicalSpace A] [Group B] [TopologicalSpace B] (e : A ≃* B) (c : Continuous e) (c' : Continuous e.symm)
    (h : Wreath B) : Wreath A := fun V W m hV hW le pr => by
  have tr (X : Subgroup A) (o : GeneralLinearForms.Unique.IsOpenNormal X) : GeneralLinearForms.Unique.IsOpenNormal (X.comap e.symm.toMonoidHom) := ⟨o.1.comap _, o.2.preimage c'⟩
  obtain ⟨t, lc, mul, onto⟩ := h _ _ m (tr V hV) (tr W hW) (Subgroup.comap_mono le) pr
  let q : A ⧸ V ≃ B ⧸ V.comap e.symm.toMonoidHom := Quotient.congr e.toEquiv fun a b => by simp [QuotientGroup.leftRel_apply]
  refine ⟨fun σ => t (e σ) ∘ q, (lc.comp_continuous c).comp (· ∘ q), fun σ τ x => ?_, fun w => ?_⟩
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    have : q (σ⁻¹ • (x : A ⧸ V)) = (e σ)⁻¹ • q x :=
      congrArg (QuotientGroup.mk (s := V.comap e.symm.toMonoidHom))
        (show e (σ⁻¹ * x) = (e σ)⁻¹ * e x by rw [map_mul, map_inv])
    simp only [comp_apply, map_mul, mul, this]
  · obtain ⟨b, m, hb⟩ := onto (w ∘ q.symm)
    exact ⟨e.symm b, m, funext fun x => (congrFun ((congrArg t (e.apply_symm_apply b)).trans hb) (q x)).trans (congrArg w (q.symm_apply_apply x))⟩

theorem s_generic : St_generic := fun k _ => by
  have := WeilAux.galoisK k
  have : IsAlgClosure k Qb := ⟨inferInstance, inferInstance⟩
  let c := IsAlgClosure.equiv k Qb (AlgebraicClosure k)
  have c₁ := LGroupGaloisRepresentations.ShapiroLemma₂.continuous_gal c
  have c₂ := LGroupGaloisRepresentations.ShapiroLemma₂.continuous_gal_symm c
  have : SecondCountableTopology GQ := (⟨GaussianFoundations.Motives.GalQ⟩ : Cpt).sc
  have : SecondCountableTopology (AbsGaloisGroupOf k) := (Homeomorph.mk (LGroupGaloisRepresentations.gal c).toEquiv c₁ c₂).isEmbedding.secondCountableTopology
  refine ⟨inferInstance, inferInstance, this, GeneralLinearForms.Unique.t_generic ⟨AbsGaloisGroupOf k⟩ (Generic.wreath _ c₁ c₂
    (GeneralLinearForms.MainStatements₂.Unique3.ModelsModuloCentre.wreath (Γ := ⟨GaussianFoundations.Motives.GalQ⟩) GeneralLinearForms.Unique.t_kummer (Gal k) k.fixingSubgroup_isOpen)), fun O o => ?_⟩
  obtain ⟨V, sub⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one isOpen_interior (mem_interior_iff_mem_nhds.2 o)
  exact ⟨V.toSubgroup, V.isNormal', V.isOpen', sub.trans interior_subset⟩

end MainClauses.ArithmeticGeometry.Name
