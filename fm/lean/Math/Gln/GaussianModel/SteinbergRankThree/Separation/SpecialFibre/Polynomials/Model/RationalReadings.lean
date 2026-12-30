import Gln.GaussianModel.SteinbergRankThree.Separation.Defs
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.PatternCoordinates
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.SeparatingCoordinate.GenericDistances
import Gln.GaussianModel.SteinbergRankThree.Separation.SpecialFibre.Polynomials.Model.Transport
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ExactModel.Defs

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Coordinates Filter Topology Separation Surface

variable [Datum] {Z : GaussianFoundations.Flow} {σ : Scale} {M K : Lin} [Tensor M] [Complete M] [Tensor K] [ValuedField K] [AdicField σ K]
  {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} {𝓜 : Model W ρ}

namespace Model.ComesFrom
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type} [MulAction 𝔾 P] {S : Surface Ω 𝔾 P} {v : S.Var} {N : NearModel W ρ v}
  (c : 𝓜.ComesFrom N)

theorem emb_cm (T) (m : T ∈ 𝓜.S.frames) (y ψ) : c.emb (T.K (𝓜.cm y) ψ) = (c.hom.frame T).K (N.cm y) ψ := by rw [c.emb_K m, c.pt_cm]

include c

theorem tendsto_cm : Tendsto N.cm (𝓜.S.generic.comap 𝓜.cm) S.generic := by
  rw [← (Ext.ofFull S).comap_generic, tendsto_comap_iff]
  exact tendsto_generic_along (S' := S.full) c.emb_cm fun T m => ⟨c.hom.mem (𝓜.frames_eq.ge m), by simpa using c.hom.width_eq (𝓜.frames_eq.ge m)⟩

theorem exists_values {A : Ω.Sub Unit} (a : N.field A) : ∃ (B : 𝓜.Fn.Sub Unit) (Y Y' : _), 𝓜.v.Values B Y ∧ v.Values A Y' ∧
    Tendsto (fun y => dist (c.emb (Y (𝓜.cm y))) (Y' (N.cm y))) (𝓜.S.generic.comap 𝓜.cm) (𝓝 0) := by
  obtain ⟨B, -, rfl⟩ := c.range_eq.ge a
  obtain ⟨Y, b, -⟩ := 𝓜.v.exists_values (𝓜.field_eq.ge trivial) (on_univ B)
  refine ⟨B, Y, (exists_values_along c.emb_cm (v' := v) b (fun k => ?_) (fun T m ψ => ?_) c.tendsto_cm).imp fun _ => .intro b⟩
  · obtain ⟨X, -, rfl⟩ := 𝓜.const_eq.le k
    exact c.emb_const X ▸ N.const_le (N.const_eq.ge (N.emb.range_self X))
  · rw [c.emb_K m, c.pt_generic]; exact c.values m ψ

end Model.ComesFrom

namespace GenericPointFieldData
variable (R : GenericPointFieldData W ρ j S₀) {N : NearModel W ρ R.v}

theorem field_pattern (u) : R.field (R.e.value R.v ((R.p.map j).pull 1 u).atPoint) := by
  refine (R.field.closed Unit).closure_subset (Metric.mem_closure_iff.2 fun ε e => ?_)
  obtain ⟨n, _, q, m, d⟩ := R.readBy u (isCompact_singleton (x := 1)) _ (half_pos e)
  have v := R.under.hasValue_mix ((R.p.map j).slots n) fun k => R.hasValue (⟨q k, m k⟩, 0, 1)
  refine ⟨_, ?_, ((Presents.hasValue_pattern R.presents R.under _).dist_le v (.of_forall fun x => ?_)).trans_lt (half_lt_self e)⟩
  · exact Partition.In.mix (P := R.field.toClass) (fun k => R.emb.range.le_adjoin R.gen (R.emb.range_self (R.p.slots n k)))
      fun _ => R.emb.range.adjoin_self R.gen _
  obtain ⟨g, z, rfl⟩ := Lam.exists_place x
  simpa [reader, dist_comm] using d j g (G_le_Gt g.2) 1 rfl z

variable (c : 𝓜.ComesFrom N) (cm : N.cm = R.cm)
include c cm

theorem tendsto_toLam : Tendsto CMPoint.toLam (𝓜.S.generic.comap 𝓜.cm) S₀.full.generic := by
  rw [← R.e.comap_generic, tendsto_comap_iff]; exact (cm ▸ c.tendsto_cm :)

theorem reads [IsRich M] (emb : N.emb = R.emb) (field : N.field = R.field) (𝒮 : Seed W ρ j) (e : 𝒮.pattern = R.p) : 𝓜.Reads 𝒮.coords := fun a => by
  have v := R.under.hasValue_mix ((𝒮.events a.1).image j.toEmb) fun i => Presents.hasValue_pattern R.presents R.under ((R.p.map j).pull 1 (a.2 i).2)
  obtain ⟨B, Y, Y', b, b', t⟩ := c.exists_values <| field.ge <| Partition.In.mix (P := R.field.toClass) (Q := (𝒮.events a.1).image R.emb.toEmb)
    (fun k => R.emb.range.le_adjoin R.gen (R.emb.range_self _)) fun i => R.field_pattern (a.2 i).2
  have t' := ((R.e.tendsToType R.v).tendsto_dist (Ext.tracks_of_values b') v).comp (R.tendsto_toLam c cm)
  rw [dist_eq_zero.2 (by rfl)] at t'
  refine ⟨B, Y, b, squeeze_zero (fun _ => dist_nonneg) (fun y => ?_) (add_zero (0 : ℝ) ▸ t.add t')⟩
  rw [← c.emb.dist_eq, c.emb_const, emb]
  refine (dist_triangle _ (Y' (N.cm y)) _).trans_eq (congrArg _ congr(dist (Y' ($cm y)) (R.e.emb $(?_))))
  obtain ⟨g, x, rfl⟩ := y.exists_eq
  simp only [Partition.map_mix, 𝒮.map_value, e, mul_zero, zero_add, Pattern.scale_zero]
  exact congrArg _ (funext fun _ => (Pattern.atPoint_smul_point ..).symm)

end GenericPointFieldData
end SteinbergRankThree
