import Gln.GaussianModel.SteinbergRankThree.Frames.JetShadows.ConstantMaps

namespace SteinbergRankThree
open GaussianFoundations GaussianFoundations.Galois Lin.Sub Maass Filter Topology

variable {Ω : Lin} [Tensor Ω] [Complete Ω] {ι : Type} [Finite ι]

open Nullstellensatz Nullstellensatz.Shadow GaussianFoundations.Flag in
theorem IsEnergyMinimisingPair.exists_max_mix {F : SubField Ω} {J : Type} [Fintype J] {b : J → ℝ} {B : J → Ω.Sub ι} (p : ∀ j, 0 ≤ b j) (m : ∀ j, F (B j))
    (U : Set Site) (τ : ℝ) : ∃ Z, F Z ∧ On U Z ∧ ∀ (σ : PartialFieldEmb F Ω) (Y), On U Y →
      τ * rk Y - ∑ j, b j * exc Y (σ (B j)) ≤ τ * rk (σ Z) - ∑ j, b j * exc (σ Z) (σ (B j)) := by
  choose I i using fun j => F.exists_incl (m j)
  have t : Terms .univ b (fun j => ind (I j)) (fun _ => 0) fun _ => 1 := ⟨fun j _ => p j, fun _ _ => lawSupportedIn_ind _⟩
  refine ⟨_, F.incl_mem _, F.incl.on ((t.supermodular.isShadowOf (isLat_class (On U)) (On.closed U ι)).mem (∑ j, b j - τ)), fun σ Y y => ?_⟩
  have s : IsShadow _ _ (ofMix U .univ b fun j => img σ.toSitedFieldEmbedding.toEmb (ind (I j))) :=
    (t.map (.ofEmb σ.toSitedFieldEmbedding.toEmb)).supermodular.isShadowOf (isLat_class (On U)) (On.closed U ι)
  rw [ofMix_img _ t] at s
  have k (Y) : τ * rk Y - ∑ j, b j * exc Y (σ (B j)) =
      Nullstellensatz.mix .univ b (fun j => (ind (I j)).map (.ofEmb σ.toSitedFieldEmbedding.toEmb)) Y - (∑ j, b j - τ) * rk Y := by
    simp only [Nullstellensatz.mix, map_ind, meanOn_ind]
    change _ = ∑ j, b j * rk (σ (F.incl (I j)) ⊓ Y) - _
    have r (X) : exc Y X = rk Y - rk (Y ⊓ X) := by rw [exc]; linarith [rk_sup_add_inf Y X]
    simp only [i, r, inf_comm, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring
  rw [k, k]
  exact s.max _ y

namespace Surface.Var
variable [IsRich Ω] {G : HaarGroup} {P : Type} [MulAction G P] {S : Surface Ω G P} (v : S.Var) {E : Profile G} {A Z : Ω.Sub ι} {ε δ σ τ : ℝ}
  (e : S.IsCell E) (a : v.field A)

noncomputable def shortfall (E : Profile G) (τ : ℝ) (A Z : Ω.Sub ι) : ℝ :=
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

theorem shade_pack {Θ : Ω.Sub (ι ⊕ Unit)} (p : IsPacking Θ) (c : v.const Θ) (i : Indep A Θ) (t : τ ∈ Set.Ico 0 1) :
    v.shade E τ (pack Θ A) = pack Θ (v.shade E τ A) := by
  have q : v.const (packBase Θ) := Class.packBase _ c
  have r (X) : pack Θ X = Θ.relImage (X ⊓ (packBase Θ).pow ι) := by rw [← p.packs.pack_inf_base, pack, relImage, inf_comm]
  have g : GraphIso Θ ⊥ ((packBase Θ).pow ι) ⊥ ⊤ := ⟨p.packs.map_fst,
    bot_unique fun x m => by simpa using (p.packs.zero_iff (x := x) (y := 0) (by simpa using m)).2 rfl, p.target,
    bot_unique fun y m => by simpa using (p.packs.zero_iff (x := 0) (y := y) (by simpa using m)).1 rfl⟩
  rw [r, r, v.shade_relImage e (Class.inf _ a (Class.pow _ (v.const_le q))) c g bot_le inf_le_right t, v.shade_inf_pow e a q i.base t.2]

end Surface.Var
end SteinbergRankThree
