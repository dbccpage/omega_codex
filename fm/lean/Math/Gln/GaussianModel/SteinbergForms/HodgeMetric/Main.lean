import Gln.GaussianModel.SteinbergForms.HodgeMetric.Purity.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Monomials.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Lengths.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.MapToModel.Main
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.PositiveWidth

noncomputable section

namespace SteinbergForms.Cover

open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms Filter Filling

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {Y : Fibre n K} {Γ P J : Type} [Group Γ] {G : DimGroup} {T : Y.Toric Γ}

theorem ToModel.not_collapses {Φ : Type} [Group Φ] [TopologicalSpace Φ] {E Fn : Lin} [Tensor E] [Complete E] [Tensor Fn] [Complete Fn] {𝓕 : Functions G Φ E Fn}
    {𝓜 : 𝓕.Framed} {e : SitedFieldEmbedding E K} (φ : ToModel T 𝓜 e) (σ) {j} (h : ¬Points.Degenerate T (φ.pt · |>.emb) j) : ¬(φ.mapped σ).Collapses j :=
  fun k => h fun X r r' ε p => by
    obtain ⟨w, l, a, m, near⟩ := k (σ.emb X) ((𝓜.field_var σ).ge (σ.emb.range_self X)) ε p
    refine ⟨w, l, a, m, ?_⟩
    rintro _ (rfl | rfl) <;> exact (near _ (T.vertex_mem_means ..)).trans_eq' (by simp; rfl)

namespace Mapped

variable [MulAction G P] {V : Variety K G P} [V.Generating] {v : V.Var} (φ : Mapped T v) {k k₀ : SubField K} {𝒰 : Ultrafilter ℕ} [Unbounded (𝒰 : Filter ℕ)]
  {𝒜 : SteinbergForms.Forms (FieldUltrapower 𝒰 K) (Unit × Fin 2) G.m} (h : v.IsForms 𝒰 𝒜) (all : v.frames = V.frames) {x : P} (dense : ∃ᶠ y in V.generic, ∃ g : G, g • x = y)
  (field : φ.Contains k k₀)
include all dense field

theorem flat (Φ : Framed Y V φ.pt) (atom : ∀ m > 0, ∃ g > 0, Φ.kernels.Atom g m) : φ.Flat h (φ.rationalOver 𝒰 k) := fun _ _ c o =>
  (Pure.generated Φ all (fun _ => φ.tendsto_pt all dense _ (φ.vertex_mem ..)) atom c o).isNarrow field Φ.generic ((φ.isRationals 𝒰 k).le c.rational) c.unit

include h in
theorem hasMonomials (erg : T.Ergodic) (flags : T.Flags) (dim : G.m + 1 = n) (ne : ∀ j, ¬φ.Collapses j)
    (atom : ∀ Φ : Framed Y V φ.pt, ∀ m > 0, ∃ g > 0, Φ.kernels.Atom g m) [Finite J] {D} {e : J → Fin 2 → Fin n → ℝ} (p : 0 ≤ e)
    (d : ∀ j k, ∑ i, e j k i = Divisor.deg D k) : HasMonomials (φ.rationalOver 𝒰 k) D (monomial <| e ·) :=
  have ⟨_, Φ, o, _⟩ := φ.exists_framed erg flags dim all dense ne h
  (φ.flat h all dense field Φ (atom Φ)).hasMonomials (φ.isRationals 𝒰 k) o flags p d

end Mapped

end SteinbergForms.Cover
