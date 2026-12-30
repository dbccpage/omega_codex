import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.Steps
import Gln.Results.Clauses.GaloisRepresentations.LGroup.ShapiroLemma
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.SatoTateUniqueness.ModuloCentre

set_option autoImplicit false

noncomputable section

open NumberField Topology Function
open GeneralLinearForms.Unique (Cpt)

namespace MainClauses.ArithmeticGeometry.Name
open LocalLanglandsTheory
open CharactersWithLocalConditions (Fld Gal)

theorem Tate.transport (k : Fld) [NumberField k] (c : Qb ≃ₐ[k] AlgebraicClosure k) :
    ∃ T : AbsGaloisGroupOf k →ₜ* GQ, Injective T ∧ IsOpenMap T ∧ ∀ g a, c (T g a) = g (c a) := by
  have c₁ := LGroupGaloisRepresentations.ShapiroLemma₂.continuous_gal c
  refine ⟨⟨(Gal k).subtype.comp (LGroupGaloisRepresentations.gal c).toMonoidHom, continuous_subtype_val.comp c₁⟩, Subtype.val_injective.comp (LGroupGaloisRepresentations.gal c).injective,
    (IsOpen.isOpenMap_subtype_val k.fixingSubgroup_isOpen).comp (Homeomorph.mk (LGroupGaloisRepresentations.gal c).toEquiv c₁ (LGroupGaloisRepresentations.ShapiroLemma₂.continuous_gal_symm c)).isOpenMap, fun g a => ?_⟩
  have app (s : Gal k) : (LGroupGaloisRepresentations.gal c).symm s (c a) = c (s.val a) := congrArg (fun b => c (s.val b)) (c.symm_apply_apply a)
  exact (app (LGroupGaloisRepresentations.gal c g)).symm.trans (congrArg (fun s : AbsGaloisGroupOf k => s (c a)) ((LGroupGaloisRepresentations.gal c).symm_apply_apply g))

theorem s_tate (gen : St_generic) (quad : St_quadratic) (fin : St_finite) (world : ExistsCompactGroupOverGalois) : St_tate := fun D k _ L _ c γ r G onto hr => by
  obtain ⟨_, _, _, -⟩ := gen k
  obtain ⟨T, inj, op, app⟩ := Tate.transport k c
  have : FiniteDimensional k (L.map c.toAlgHom) := (L.equivMap c.toAlgHom).toLinearEquiv.finiteDimensional
  have ker : IsOpen (r.ker : Set (AbsGaloisGroupOf k)) := Subgroup.isOpen_mono (fun g hg => AlgEquiv.ext fun a => Subtype.ext (c.injective ((hr g a).symm.trans
    ((IntermediateField.mem_fixingSubgroup_iff (L.map c.toAlgHom) _).1 hg _ ⟨a, a.2, rfl⟩)))) (L.map c.toAlgHom).fixingSubgroup_isOpen
  obtain ⟨Q, hQ, no⟩ := quad D (r.ker.map T.toMonoidHom) (op _ ker)
  obtain ⟨_, ⟨g₀, (one : r g₀ = 1), rfl⟩, out⟩ := SetLike.not_le_iff_exists.1 no
  let P := Q.comap T.toMonoidHom
  have oP : IsOpen (P : Set (AbsGaloisGroupOf k)) := hQ.1.preimage T.continuous
  have : CompactSpace P := isCompact_iff_compactSpace.1 (P.isClosed_of_isOpen oP).isCompact
  have : SecondCountableTopology GQ := (⟨GaussianFoundations.Motives.GalQ⟩ : Cpt).sc
  let ι : P →ₜ* AbsGaloisGroupOf k := ⟨P.subtype, continuous_subtype_val⟩
  have rg : Set.range ι = P := Subtype.range_coe
  obtain ⟨W, δ, ov, types, hil, tw⟩ := world
  obtain ⟨η, i, hi⟩ := tw D Q hQ
  have : TotallyDisconnectedSpace (⟨GQ⟩ : Cpt) := inferInstanceAs (TotallyDisconnectedSpace GQ)
  refine ⟨Q, ⟨P⟩, ι, hQ, Subtype.val_injective, rg ▸ oP, fin W ⟨GQ⟩ ⟨P⟩ δ Q η i (T.comp ι) ov types hil (Subgroup.normal_of_index_eq_two hQ.2.1) hQ.1 hi
    (inj.comp Subtype.val_injective) (op.comp oP.isOpenMap_subtype_val).isOpen_range fun g => g.2, fun s => ?_, fun z => ?_⟩
  · obtain ⟨g, rfl⟩ := onto s
    by_cases m : g ∈ P
    · exact ⟨⟨g, m⟩, rfl⟩
    · refine ⟨⟨g * g₀, Subgroup.mem_comap.2 ?_⟩, (map_mul r g g₀).trans (by rw [one, mul_one])⟩
      rw [map_mul, Subgroup.mul_mem_iff_of_index_two hQ.2.1]
      exact iff_of_false m out
  · have e : T (γ z) = D.gal z := AlgEquiv.ext fun a => c.injective ((app _ a).trans (G.apply z a))
    rw [← e]
    exact Set.ext_iff.1 rg _

end MainClauses.ArithmeticGeometry.Name
