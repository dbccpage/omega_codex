import Gln.GaussianModel.SteinbergForms.Frames.ThickPoints.Defs
import Gln.GaussianModel.SteinbergRankThree.Frames.ThickPoints.Rationality.ApproximateMaximisers

namespace SteinbergForms
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology Cell

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι]

open Nullstellensatz Nullstellensatz.Shadow GaussianFoundations.Flag in
theorem exists_max_mix {J : Type} [Fintype J] {b : J → ℝ} (p : ∀ j, 0 ≤ b j) (B : J → Ω.Sub ι) (U : Set Site) (τ : ℝ) : ∃ Z, On U Z ∧
    ∀ {L : Lin} [Tensor L] [Complete L] (σ : SitedFieldEmbedding Ω L) (Y), On U Y →
      τ * rk Y - ∑ j, b j * exc Y (σ (B j)) ≤ τ * rk (σ Z) - ∑ j, b j * exc (σ Z) (σ (B j)) := by
  have t : Terms .univ b (fun j => ind (B j)) (fun _ => 0) fun _ => 1 := ⟨fun j _ => p j, fun _ _ => lawSupportedIn_ind _⟩
  refine ⟨_, (t.supermodular.isShadowOf (isLat_class (On U)) (On.closed U ι)).mem (∑ j, b j - τ), fun σ Y y => ?_⟩
  have s : IsShadow _ _ (ofMix U .univ b fun j => img σ.toEmb (ind (B j))) :=
    (t.map (.ofEmb σ.toEmb)).supermodular.isShadowOf (isLat_class (On U)) (On.closed U ι)
  rw [ofMix_img _ t] at s
  have k (Y) : τ * rk Y - ∑ j, b j * exc Y (σ (B j)) =
      Nullstellensatz.mix .univ b (fun j => (ind (B j)).map (.ofEmb σ.toEmb)) Y - (∑ j, b j - τ) * rk Y := by
    simp only [Nullstellensatz.mix, map_ind, meanOn_ind]
    change _ = ∑ j, b j * rk (σ (B j) ⊓ Y) - _
    have r (X) : exc Y X = rk Y - rk (Y ⊓ X) := by rw [exc]; linarith [rk_sup_add_inf Y X]
    simp only [r, inf_comm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  rw [k, k]
  exact s.max _ y

namespace Variety.Var
variable [IsRich Ω] {G : DimGroup} {P : Type} [MulAction G P] {S : Variety Ω G P} (v : S.Var) {E : Cell G} {A Z : Ω.Sub ι} {ε δ σ τ : ℝ}
  (e : S.IsCell E) (a : v.field A)

noncomputable def shortfall (E : Cell G) (τ : ℝ) (A Z : Ω.Sub ι) : ℝ :=
  τ * rk (v.shade E τ A) - v.acts E (v.shade E τ A) A - (τ * rk Z - v.acts E Z A)

include e a

theorem le_shortfall (σ τ Z) : (τ - σ) * exc (v.shade E σ A) Z ≤ v.shortfall E τ A Z ∧ (σ - τ) * exc Z (v.shade E σ A) ≤ v.shortfall E τ A Z := by
  have m := v.shade_max e a σ
  generalize v.shade E σ A = X at m
  have k := v.acts_sup_add_inf e a a X Z
  rw [sup_idem, inf_idem] at k
  have r := rk_sup_add_inf X Z
  simp only [shortfall, exc, sup_comm Z]
  constructor
  · linear_combination k + m (X ⊓ Z) + v.shade_max e a τ (X ⊔ Z) - σ * r
  · linear_combination k + m (X ⊔ Z) + v.shade_max e a τ (X ⊓ Z) - τ * r

theorem eventually_dist_shade (τ) (p : 0 < ε) : ∀ᶠ σ in 𝓝[>] τ, ∀ Z, v.shortfall E σ A Z ≤ (σ - τ) * ε → dist Z (v.shade E τ A) ≤ 3 * ε := by
  have c : Tendsto (fun σ => 2 * σ - τ) (𝓝[>] τ) (𝓝[≥] τ) := tendsto_nhdsWithin_iff.2
    ⟨(Continuous.tendsto' (by fun_prop) _ _ (by ring)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun σ (l : τ < σ) => show τ ≤ _ by linarith⟩
  filter_upwards [self_mem_nhdsWithin, c.eventually (Metric.tendsto_nhds.1 (v.tendsto_shade e a τ) ε p)] with σ (l : τ < σ) d Z z
  have lo := le_of_mul_le_mul_left ((v.le_shortfall e a τ σ Z).1.trans z) (sub_pos.2 l)
  have hi : exc Z (v.shade E (2 * σ - τ) A) ≤ ε := le_of_mul_le_mul_left (by linarith [(v.le_shortfall e a (2 * σ - τ) σ Z).2]) (sub_pos.2 l)
  rw [dist_eq_excess_add_excess] at d ⊢
  linarith [excess_triangle₄ Z (v.shade E (2 * σ - τ) A) (v.shade E τ A), exc_nonneg (v.shade E τ A) (v.shade E (2 * σ - τ) A)]

end Variety.Var
end SteinbergForms
