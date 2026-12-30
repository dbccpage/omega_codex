import Gln.Results.AllFields.WeilFormGalois.Steps
import Gln.Results.AllFields.Lifts.LocalFields
import Gln.Results.AllFields.WeilDeligne.ReadingsGaloisTransport
import Gln.Reciprocity.AllWeights.GaloisRepresentations.AutomorphicToGalois.Uniqueness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField Filter Topology

noncomputable section
namespace SectionsAndComplements.Close.Gr
open MainClauses.ArithmeticGeometry FunctorialLifts Place.LocalGaloisReading
open CharactersWithLocalConditions (Qb)
open LocalCorrespondence (lf)
open WeilDeligneTheory (weil)

theorem s_dense : St_dense := fun F _ _ S hS => by
  obtain ⟨f⟩ := nonempty_algHom ℚ F Qb
  obtain ⟨k, _, σ, -⟩ := FunctorialLifts.exists_model f.toRingHom
  obtain ⟨J, h⟩ := exists_lies σ
  have : IsAlgClosure k Qb := ⟨inferInstance, .tower_top (K := ℚ) k⟩
  obtain ⟨φ, cont, hφ⟩ := exists_hom (K := k) (F := F) J.symm.toRingHom fun s => conjugate J.symm s
    (σ.surjective.forall.2 fun a => by rw [← h, J.symm_apply_apply]; exact s.commutes a)
  refine dense_iff_inter_open.2 fun O o ⟨g, hg⟩ => ?_
  obtain ⟨C, clopen, mem, sub⟩ := compact_exists_isClopen_in_isOpen o hg
  obtain ⟨s, hs⟩ := conjugate (F := k) J g fun a => show g (J a) = J a by rw [h, g.commutes]
  obtain rfl : φ s = g := AlgEquiv.ext (J.surjective.forall.2 fun z =>
    (J.symm_apply_eq.1 ((hφ s _).trans (congrArg s (J.symm_apply_apply z)))).trans (hs z))
  by_contra no
  refine (C.notMem_iff_boolIndicator _).2 (congrFun (ReciprocityAllWeights.GaloisAwayFromEll.eq_of_frobenius (((continuous_boolIndicator_iff_isClopen C).2 clopen).comp cont) (continuous_const (y := false))
    (((AutomorphicRepresentationsGL.plE σ).symm.injective.tendsto_cofinite.eventually hS).mono ((AutomorphicRepresentationsGL.plE σ).surjective.forall.2 fun v a P max lies t acts => ?_))) s) mem
  rw [Equiv.symm_apply_apply] at a
  obtain ⟨c, ι₀, p₀, -, alg⟩ := FinitePlaceParameters.pre σ v
  let x : WeilDeligneTheory.Pt := ⟨k, inferInstance, AutomorphicRepresentationsGL.plE σ v, P, max, lies.1.symm⟩
  obtain ⟨ι, p⟩ := LocalCorrespondence.dw4.1 (lf v) x c p₀.tp
  obtain ⟨θ, eq, deg, -⟩ := LocalCorrespondence.Fin0.dw3 _ _ _ _ p
  have d : WeilDeligneTheory.IsDeg k P (t.restrictScalars ℚ) 1 := ⟨mem_gal.2 t.commutes, 1, 0, rfl, fun y => by
    rw [pow_zero, pow_one, pow_one, show GaloisComparison.qq k P = _ from (weil.phi x).2.2.2]; exact acts y⟩
  obtain ⟨w, e⟩ := θ.surjective ⟨_, (weil.mem x _).2 ⟨_, d⟩⟩
  replace e := congrArg Subtype.val e
  refine (C.notMem_iff_boolIndicator _).1 fun m => no ⟨_, sub m, v, a, ι.comp J.symm.toRingHom, w⁻¹, σ.surjective.forall.2 fun y => ?_,
    congrArg (-·) ((deg w).symm.trans ((congrArg _ e).trans (weil.uniq x _ _ d))), fun z => (congrArg ι (hφ _ z)).trans (.trans ?_ (eq _ _))⟩
  · exact (congrArg ι (J.symm_apply_eq.2 (h y).symm)).trans ((p.alg y).trans ((p₀.alg y).symm.trans (alg y)))
  · exact congrArg (fun u : CharactersWithLocalConditions.G => ι (u _)) (((x.W.subtype.comp θ.toMonoidHom).map_inv w).trans (congrArg (·⁻¹) e)).symm

end SectionsAndComplements.Close.Gr
