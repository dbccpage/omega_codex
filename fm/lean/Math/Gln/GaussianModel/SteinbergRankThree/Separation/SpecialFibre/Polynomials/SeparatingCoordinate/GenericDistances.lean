import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SeparatingCoordinate.Defs
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.FaithfulAction
import Gln.GaussianModel.SteinbergRankThree.Coordinates.Algebraic.CoordinateFunctions.Generation

namespace SteinbergRankThree.Coordinates.Presents
open Filter Topology GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Half

variable [Datum] {σ : Scale} {K K' : Lin} [Tensor K] [ValuedField K] [AdicField σ K] [Tensor K'] [Complete K'] [IsRich K'] {P' : Type}
  [MulAction 𝔾 P'] {S : Surface K 𝔾 Lam.Point} {S' : Surface K' 𝔾 P'} {e : S.Ext S'} {v : S'.Var} (h : Presents S)
include h

theorem hasValue_pattern (u : e.Under v) (p : Pattern K) : e.HasValue v p.atPoint (e.value v p.atPoint) := by
  obtain ⟨T, c, o⟩ := p.exists_on
  obtain ⟨g, d⟩ := Site.exists_disjoint c c
  have f : p.Fresh (p.label.image (perm g)) := ⟨p.uniform.image _, T, _, c, c.image g, d, o, fun V => On.image (o.label V) g⟩
  obtain ⟨Q, -, -, r⟩ := f.exists_countable_coordinate_generators
  refine Surface.Ext.hasValue_of_near fun ε pos => ?_
  obtain ⟨n, _, q, -, d⟩ := r.exists_mix pos
  refine ⟨_, _, u.hasValue_mix (p.slots n) fun k => h.hasValue u (q k), .of_forall fun x => ?_⟩
  obtain ⟨g, z, rfl⟩ := Lam.exists_place x
  simpa using d g (G_le_Gt g.2) z

theorem settles (f : Lam.frames K ⊆ S.frames) (L : Lam.Label K Hs Γ G) (u : e.Under v) (p : Pattern K) : p.DistancesTendToGeneric S.generic :=
  ⟨generic_inf_neBot f L 1, fun _ => ⟨_, (h.hasValue_pattern u _).tendsto_dist (h.hasValue_pattern u _)⟩⟩

end SteinbergRankThree.Coordinates.Presents
