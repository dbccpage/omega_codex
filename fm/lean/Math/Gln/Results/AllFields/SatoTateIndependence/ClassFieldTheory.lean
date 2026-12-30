import Gln.Results.AllFields.SatoTateIndependence.CentralProduct
import Gln.Results.Clauses.GaloisRepresentations.SatoTateConjugacy.CompactLanglandsGroup

set_option autoImplicit false

noncomputable section

open GeneralLinearForms.MainStatements₂.LanglandsGroupUniqueness (into gal gal_snd)
open GeneralLinearForms.Unique (pre)

namespace SectionsAndComplements.Close.Gr.Two
open LocalLanglandsTheory MainClauses.ArithmeticGeometry
open CharactersWithLocalConditions (Gal)

theorem langlands_group_with_class_field_theory : ExistsCompactGroupOverGalois := by
  obtain ⟨-, -, -, L, D, θ, J, M, -, h, l, -⟩ := langlandsGroupDefinitionsAgree_holds
  obtain ⟨s⟩ := M.shape.split
  have a := Name.CompactLanglandsGroup.abelian s ⟨M.shape, (h ℚ).1.bijection, (h ℚ).1.finite, (h ℚ).1.infinite⟩
  refine ⟨D, l, fun k _ => ?_⟩
  let e : D.Z ≃ₜ* Multiplicative ℝ × s.G := θ.symm.trans s.f
  have g (z) : gal s (e z).2 = D.gal z := (gal_snd s M.shape (θ.symm z)).trans ((J.gal _).symm.trans (congrArg D.gal (θ.apply_symm_apply z)))
  have g' (x) : D.gal (e.symm x) = gal s x.2 := by rw [← g, e.apply_symm_apply]
  have o : IsOpen (pre (gal s) (Gal k) : Set s.G) := k.fixingSubgroup_isOpen.preimage (gal s).continuous
  have : CompactSpace (pre (gal s) (Gal k)) := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  let p : Transfer.Grp D k →ₜ* pre (gal s) (Gal k) := ⟨.mk' (fun z => ⟨(e z).2, show gal s _ ∈ Gal k from (g z).symm ▸ z.2⟩) fun x y => Subtype.ext (congrArg Prod.snd (map_mul e x.1 y.1)),
    (e.continuous.comp continuous_subtype_val).snd.subtype_mk _⟩
  let q : Multiplicative ℝ × pre (gal s) (Gal k) →ₜ* Transfer.Grp D k := ⟨.mk' (fun x => ⟨e.symm (x.1, x.2), show D.gal _ ∈ Gal k from (g' (x.1, x.2)).symm ▸ x.2.2⟩) fun x y =>
    Subtype.ext (map_mul e.symm (x.1, x.2.1) (y.1, y.2.1)), (e.symm.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have pq (x) : p (q x) = x.2 := Subtype.ext (congrArg Prod.snd (e.apply_symm_apply _))
  have qp (z : Transfer.Grp D k) : q ((e z).1, p z) = z := Subtype.ext (e.symm_apply_apply _)
  refine ⟨⟨pre (gal s) (Gal k)⟩, p, ⟨⟨q.comp (.inr _ _), fun x => pq _⟩, fun z m => Subgroup.mem_center_iff.2 fun y => ?_, ?_⟩,
    GeneralLinearForms.Unique.OpenP.abel (G := ⟨s.G⟩) _ o a.1, GeneralLinearForms.Unique.OpenP.hilbert (G := ⟨s.G⟩) _ o a.2⟩
  · rw [← qp y, ← qp z, show p z = 1 from m, ← map_mul, ← map_mul]
    exact congrArg q (Prod.ext (mul_comm _ _) ((mul_one _).trans (one_mul _).symm))
  · have : (p.toMonoidHom.ker : Set _) = Set.range fun t : ℝ => q (.ofAdd t, 1) :=
      Set.ext fun z => ⟨fun m => ⟨(e z).1.toAdd, (show p z = 1 from m) ▸ qp z⟩, fun ⟨t, m⟩ => m ▸ pq _⟩
    exact this ▸ isPreconnected_range (q.continuous.comp (continuous_ofAdd.prodMk continuous_const))

end SectionsAndComplements.Close.Gr.Two
