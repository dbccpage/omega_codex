import Gln.GaussianModel.Ramanujan.GramIntersectionMatrix.Excess.KoszulResolution
import Gln.GaussianModel.Ramanujan.Cycles.Jacobian.HyperplaneClass
import Gln.GaussianModel.Ramanujan.Cycles.Degree.Basic
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong

noncomputable section
namespace RamanujanBound
open Function CategoryTheory Variety Excess
variable {k : Type} [Field k] {X : Variety k} {J : Ideal X.A} {x : X.Point}

namespace Excess
variable (simple : ∀ x ∈ X.zeros J, ∀ a ∈ x.ideal, ∃ b ∉ x.ideal, b * a ∈ J)
include simple

theorem isMax_of_simple (hx : x ∈ X.zeros J) : IsMax x := fun y l a ha =>
  let ⟨_, hb, e⟩ := simple y (fun _ h => l (hx h)) a ha
  (x.isPrime.mem_or_mem (hx e)).resolve_left fun h => hb (l h)

variable [X.Projective]

theorem finite_of_simple : (X.zeros J).Finite :=
  (finite_minimal (isClosed_zeros J)).subset fun _ hx => ⟨hx, fun _ hy l => isMax_of_simple simple hy l⟩

theorem sum_of_simple [X.Homog J] [Fintype (X.zeros J)] {B : Type*} [AddCommGroup B] {l : X.Mod → B} (hl : IsAdditive .univ l) :
    l (X.O.quot J) = ∑ x : X.zeros J, l x.1.sheaf := by
  classical
  rw [← hl.pi fun _ => onAll _]
  refine hl.of_isoOn (onAll _) (Mod.piLift fun x : X.zeros J => Mod.quotMap (𝟙 X.O) J x.1.ideal x.2) (.mk (injOn_iff.2 ?_) (surjOn_iff.2 fun y _ n => ?_))
  · rintro y - ⟨a⟩ e
    suffices ∃ b ∉ y.ideal, b * a ∈ J from this.imp fun _ h => ⟨h.1, (Submodule.Quotient.mk_eq_zero J).2 h.2⟩
    by_cases hy : J ≤ y.ideal
    · exact simple y hy a ((Submodule.Quotient.mk_eq_zero _).1 (congrFun e ⟨y, hy⟩))
    · obtain ⟨b, hb, n⟩ := SetLike.not_le_iff_exists.1 hy
      exact ⟨b, n, J.mul_mem_right _ hb⟩
  · obtain ⟨b, hb, by'⟩ := SetLike.not_le_iff_exists.1 fun h : Finset.inf {x : X.zeros J | x.1 ≠ y} (·.1.ideal) ≤ y.ideal =>
      let ⟨x, ne, l⟩ := y.isPrime.inf_le'.1 h
      (Finset.mem_filter.1 ne).2 ((isMax_of_simple simple x.2).eq_of_le l)
    obtain ⟨a, ha⟩ : ∃ a, ∀ h, Submodule.Quotient.mk a = n ⟨y, h⟩ := by
      by_cases h : y ∈ X.zeros J
      exacts [(y.ideal.mkQ_surjective (n ⟨y, h⟩)).imp fun _ e _ => e, ⟨0, (absurd · h)⟩]
    refine ⟨b, by', b • Submodule.Quotient.mk a, (map_smul ..).trans (funext fun x => ?_)⟩
    obtain rfl | ne := eq_or_ne x.1 y
    · exact congr(b • $(ha x.2))
    · have := x.1.over.kills b (Submodule.mem_finsetInf.1 hb x (by simpa))
      exact (this _).trans (this _).symm

end Excess

theorem Variety.BundleOfRank.eulerClass_eq_ncard [IsAlgClosed k] [X.Projective] [X.Integral] {E : X.Mod}
    (h : X.BundleOfRank E X.dim) (s : X.SmoothAlong ⊥) (v : E ⟶ X.O)
    (simple : ∀ x ∈ X.zeros v.hom.range, ∀ a ∈ x.ideal, ∃ b ∉ x.ideal, b * a ∈ v.hom.range) (g : X.G) :
    E.eulerClass (·.euler g) = (X.zeros v.hom.range).ncard := by
  have : X.Homog v.hom.range := .of_mod inferInstance
  have := (finite_of_simple simple).fintype
  have one (x : X.zeros v.hom.range) : x.1.sheaf.euler g = 1 := by
    have m := isMax_of_simple simple x.2
    simpa [Jacobian.euler_point m] using Jacobian.twist_point Jacobian.additive_euler m g
  rw [(isAdditive_euler _ g).eulerClass_of_isLocalCompleteIntersectionOf h v fun x hx => ?_]
  · exact (sum_of_simple simple (isAdditive_euler _ g)).trans (by simp [one])
  have := s.regular x (by simp)
  have m : Ideal.map (algebraMap X.A x.Ring) v.hom.range = IsLocalRing.maximalIdeal _ :=
    ((Ideal.map_mono hx).antisymm (Ideal.map_le_iff_le_comap.2 fun a ha => Point.algebraMap_mem_map.2 (simple x hx a ha))).trans
      Localization.AtPrime.map_eq_maximalIdeal
  obtain ⟨l, q, p, e⟩ := x.exists_params (J := v.hom.range) (by rw [m]; infer_instance)
  have n := p.length (e.trans m)
  rw [List.length_map, IsLocalization.AtPrime.ringKrullDim_eq_height x.ideal x.Ring, x.height_eq, Point.dim_eq_zero.2 (isMax_of_simple simple hx)] at n
  exact ⟨l, q, mod_cast n⟩

end RamanujanBound
