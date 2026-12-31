import Gln.GaussianModel.SteinbergRankThree.Frames.PolynomialGrowth.SmallVariation
import Gln.GaussianModel.SteinbergRankThree.Frames.ReaderField.Symmetries

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Coordinates Filter Topology
open scoped Pointwise

variable [Datum] {σ : Scale}

theorem Coordinates.Presents.holderClass {K K' : Lin} [Tensor K] [Complete K] [IsRich K] [AdicAction σ K] [Tensor K'] [Complete K'] [IsRich K'] {P' : Type}
    [MulAction 𝔾 P'] {S : Surface K 𝔾 Lam.Point} {S' : Surface K' 𝔾 P'} {e : S.Ext S'} {v : S'.Var} (h : Presents S) (u : e.Under v) (q : Reader K) :
    v.holderClass 13 (e.value v q.atPoint) := by
  choose V k n using fun a => (q.isThickness_thicks a).compact
  choose c _ top using fun a => (q.isThickness_thicks a).exists_le
  obtain ⟨H, l, t⟩ := ((eventually_ge_atTop (q.degreeAt 0)).and (eventually_all.2 fun a => eventually_ge_atTop (c a))).exists
  obtain ⟨w, -, b⟩ := h.eventually_built (isCompact_iUnion k) H
  obtain ⟨Z, R, z, r, d, o, i⟩ := q.apart
  refine u.holderClass q.toPattern z r d i (w := w) (μ := q.weight) (h.hasValue u q) ?_
  filter_upwards [b q (fun a x p => ⟨(top a x).trans (t a), Set.mem_iUnion.2 ⟨a, by_contra fun h => (n _ _ h).not_gt p⟩⟩) l Z z o
    (Reader.stacks_of_sites i d)] with ε ⟨α, thick, _, b⟩
  obtain ⟨I, b⟩ := b 0
  have one : (1 : ℝ) • α = α := by ext; simp
  have (y : GaussianFoundations.Flag (K.Sub Unit)) : (1 : ℝ) • y = y := DFunLike.ext _ _ fun t => by simp [GaussianFoundations.Flag.smul_apply]
  exact ⟨α, I, thick, by simpa [Reader.stack, this, one] using b⟩

namespace GenericPointFieldData
variable {Z : GaussianFoundations.Flow} {M K : Lin} [Tensor M] [Complete M] [IsRich M] [Tensor K] [ValuedField K] [AdicField σ K]
  {W : Weil Z} {ρ : Action Z M} {j : SitedFieldEmbedding M K} {S₀ : Surface K 𝔾 Lam.Point} (R : GenericPointFieldData W ρ j S₀)

theorem uniform_gen (a) : R.symmetries.uniformClass (R.gen a) := by
  refine ⟨R.gen_mem a, fun φ V cV => ?_⟩
  obtain ⟨𝒦, c, k⟩ := R.exists_compact_Fr (a.1, Scaled.move φ.1 a.2)
  let τ := (R.symmetries.scaling φ).aut
  obtain ⟨C, tame⟩ := Presents.tame R.presents R.under (a.1.1.map j) ((cV.image (f := fun u => (τ u).1⁻¹) (continuous_subtype_val.comp τ.continuous).inv).mul c)
  refine ⟨Real.exp (a.2.1 + Z.pos φ.1.1) * C, fun u m s => ?_⟩
  obtain ⟨g, n, e⟩ := k s
  have eq : R.symmetries.act (φ * R.symmetries.Fr s) (R.v.act u (R.gen a)) = R.gen (a.1, a.2.1 + Z.pos φ.1.1 + s, (τ u).1⁻¹ * g) := by
    rw [R.symmetries.act_act _ _ (R.gen_mem a), R.symmetries.aut_mul, R.symmetries.aut_Fr]
    show R.v.act (τ u) (R.act (φ * W.Fr s) _) = _
    rw [R.act.mul_apply _ _ (R.gen_mem a), act_gen, e, gen, gen, Presents.act_value R.presents R.under]
    simp [reader, Reader.translate_scale, Reader.translate_mul]
  rw [eq]
  refine ⟨(R.hasValue _).field, fun T f o => (le_div_iff₀' T.width_pos).1 ?_⟩
  exact ((tame _ (Set.mul_mem_mul (Set.mem_image_of_mem _ m) n)).deficit_le _ f.1 o).trans_eq (by simp [Real.exp_add _ s, mul_right_comm])

theorem hasSteady : R.symmetries.HasDenseSteady :=
  R.symmetries.hasSteady_of_generators (A := R.gen) le_rfl R.uniform_gen fun _ => Presents.holderClass R.presents R.under _

end GenericPointFieldData
end SteinbergRankThree
