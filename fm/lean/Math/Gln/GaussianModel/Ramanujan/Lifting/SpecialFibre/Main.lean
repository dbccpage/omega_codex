import Gln.GaussianModel.Ramanujan.Lifting.FlatModel
import Gln.GaussianModel.Ramanujan.Lifting.SpecialFibre.GenericArc
import Gln.GaussianModel.Ramanujan.Lifting.SpecialFibre.Divisor

noncomputable section
namespace RamanujanBound.Lift
open Variety
open scoped PowerSeries

namespace Special
variable {k : Type} [Field k] {P : Variety k}

def constant : k⟦X⟧ →ₐ[k] k := ⟨PowerSeries.constantCoeff, by simp⟩

theorem isFibre [P.Projective] {ι : Type} [Finite ι] {F : P.Family ι} {c : ι → k} (h : F.FlatAt P.A c) {a : ι → k⟦X⟧} (e : ∀ i, constant (a i) = c i) :
    IsFibre (toGround (F.specialise constant e)) (algebraMap k⟦X⟧ (F.fibre a).A .X) where
  commutes z := (F.specialise_algebraMap constant e _).trans (congrArg _ (constant.commutes z))
  deg_bijective := Function.bijective_id
  surjective := F.specialise_surjective constant e
  le_irr := show (F.fibre a).irr.map (F.specialise constant e).ring ≤ _ by
    rw [F.fibre_irr, Ideal.map_map, ← Map.comp_ring, F.fibreMap_comp_specialise]
    exact Ideal.le_radical
  mem := SetLike.algebraMap_mem_graded (F.fibre a).deg PowerSeries.X
  ker := (F.ker_specialise constant e).trans <| by
    rw [show RingHom.ker (constant (k := k)) = .span {.X} from Ideal.ext fun _ => (Ideal.mem_span_singleton.trans PowerSeries.X_dvd_iff).symm,
      Ideal.map_span, Set.image_singleton]
    rfl
  regular := Variety.injOn_iff.2 fun y _ => Variety.injOn_iff.1 (regularSeq_singleton.1 (h.arc e)) (groundPoint y) trivial

variable (B : P.Params) (a : B.τ → k⟦X⟧) (J : Ideal P.A)

@[simps] def family : P.Family B.τ :=
  ⟨fun v => B.deg (B.block v), fun v => B.lead (B.block v), B.eqn, fun _ => B.lead_mem _, B.eqn_mem,
    fun _ x h => (B.free x _ h).imp fun _ e => ⟨congrArg B.lead e.1, e.2⟩⟩

theorem ideal_zero : (family B).ideal 0 = B.ideal := by simp [Family.ideal, Params.ideal]

theorem ideal_arc : ((family B).extend k⟦X⟧).ideal a = arcIdeal B a :=
  congrArg (Ideal.span <| .range ·) <| funext fun v => congrArg (1 ⊗ₜ[k] B.eqn v - · ⊗ₜ[k] B.lead (B.block v)) (mul_one (a v))

theorem mem_model (r : ((family B).fibre a).A) : r ∈ (model B a J).map (cutMap _ _).ring ↔
    ∃ i, algebraMap k⟦X⟧ _ .X ^ i * r ∈ J.map ((family B).fibreMap a).ring := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
  refine (Ideal.mem_quotient_iff_mem ((ideal_arc B a).trans_le arcIdeal_le)).trans (exists_congr fun i => ?_)
  rw [← ideal_arc, ← Ideal.mem_quotient_iff_mem_sup, Ideal.map_map, Algebra.smul_def, map_pow]
  rfl

end Special

open Special in
theorem flatLimit_class {k} [Field k] {P : Variety k} [P.Projective] {B : P.Params} (hB : B.Regular) {a : B.τ → k⟦X⟧} (ha : IsArc a)
    (J : Ideal P.A) [P.Homog J] {n} (perfect : P.ProjDimLE (P.zeros J) (P.O.quot J) n) {M} [AddCommGroup M] {l : (P.cut B.ideal).Mod → M}
    (hl : Variety.IsAdditive ((P.cutMap B.ideal).pt ⁻¹' P.zeros J) l) :
    l ((P.cutMap B.ideal).pull (P.O.quot (flatLimit B a J))) = Variety.altSum l ((P.cutMap B.ideal).tor (P.O.quot J)) := by
  suffices ∀ (I) [P.Homog I], (family B).ideal 0 = I → ∀ l : (P.cut I).Mod → M, Variety.IsAdditive ((P.cutMap I).pt ⁻¹' P.zeros J) l →
    l ((P.cutMap I).pull (P.O.quot (flatLimit B a J))) = Variety.altSum l ((P.cutMap I).tor (P.O.quot J)) from this _ (ideal_zero B) l hl
  rintro _ _ rfl l hl
  have flat : (family B).FlatAt P.A 0 :=
    Family.flatAt_of_list _ Finset.univ.nodup_toList (by simp) (by simpa [Params.Regular, Params.forms, Function.comp_def] using hB)
  have := homog_ground (k := k) (Y := (family B).fibre a) ((model B a J).map (cutMap _ _).ring)
  exact (isFibre flat (a := a) ha.zero).limit_class (f := fromGround ((family B).fibreMap a))
    (Map.ext (RingHom.ext ((family B).specialise_fibreMap constant (c := 0) ha.zero)) rfl)
    (fun _ _ u i y => flatOn_arc _ ha.independent u i (groundPoint y)) perfect (mem_model B a J)
    ((Ideal.map_map (special P).toRingHom _).trans (Ideal.map_map (cutMap _ _).ring ((family B).specialise constant (c := 0) ha.zero).ring).symm) hl

end RamanujanBound.Lift
