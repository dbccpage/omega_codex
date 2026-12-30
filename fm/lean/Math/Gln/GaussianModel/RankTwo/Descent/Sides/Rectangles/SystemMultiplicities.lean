import Gln.GaussianModel.RankTwo.Descent.Sides.Rectangles.QuadricFibres
import Gln.GaussianModel.RankTwo.Descent.Sides.AuxiliarySystems.FlatLattice

namespace RankTwoForms.Points.Quadrics
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology ValuedField Descent
variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} (Q : Quadrics S f) {s : ℝ × ℝ} {ε τ : ℝ}

theorem eventually_exists_isSlim (A : ℝ) (t : 0 < τ) (e : 0 < ε) : ∀ᶠ p in late, ∃ T : Sys Ω × ℝ → Samp K Q.P, ∀ᶠ q in S.variety.pads τ,
    (∀ i, ∀ Λ ≥ 0, (S.height i).tilt q.1 Λ ≤ ε) → Q.IsSlim q (T q) p A ε := by
  refine (Q.exists_flat A t e).mono fun p h => (skolem.1 h).imp fun T h => ?_
  filter_upwards [h, S.variety.pads_over τ] with q h o k
  have x := fixed_sysOver f o.1.top k
  exact ⟨h, o.2, x.1, x.2⟩

theorem typed_of_rulers (r : Q.fibres.HasWideGeneratingCuts ∧ Q.fibres.swap.HasWideGeneratingCuts) (s0 : 0 < s.1 ∧ 0 < s.2) (e : 0 < ε) : ∃ δ > 0, ∀ᶠ a in atTop, ∀ᶠ A in atTop,
    ∀ᶠ τ in 𝓝[>] 0, ∀ᶠ p in late, ∃ good ∈ S.variety.pads τ, ∃ η > 0, ∀ U X, MeasurableSet U → Q.Sided s X U A p τ good η δ →
      ∃ Z, Q.Typed s Z U a p ε ∧ dist ((S.surf.map f).cls Z) ((S.surf.map f).cls X) ≤ ε := by
  obtain ⟨s₁, s₂⟩ := s0
  have d₁ := mul_pos two_pos s₁; have d₂ := mul_pos two_pos s₂
  obtain ⟨δ, ⟨h, h'⟩, δ0, small⟩ := (((hasRect_of_fullSides r s₁ d₂ d₁ s₂ e).and (hasRect_of_fullSides r d₁ s₂ s₁ d₂ e)).and
    (Ioc_mem_nhdsGT (by positivity : 0 < min (min 1 (ε / 2)) (min (ε * s.1 / 18) (ε * s.2 / 18))))).exists
  obtain ⟨⟨δ1, _⟩, _, _⟩ : (δ ≤ 1 ∧ δ ≤ ε / 2) ∧ δ ≤ ε * s.1 / 18 ∧ δ ≤ ε * s.2 / 18 := by simpa only [le_min_iff] using small
  refine ⟨δ, δ0, ?_⟩
  filter_upwards [h, h'] with a h h'
  filter_upwards [h, h'] with A h h'
  filter_upwards [Ioc_mem_nhdsGT (half_pos δ0)] with τ ⟨t, le⟩
  replace le : 2 * τ ≤ δ := by linarith
  filter_upwards [h, h', Q.eventually_exists_isSlim A t δ0] with p h h' ⟨T, good⟩
  obtain ⟨η, η0, small, big⟩ : ∃ η > 0, η ≤ τ ^ 2 ∧ 4 * A ^ 2 + 2 ≤ η⁻¹ :=
    ⟨min (τ ^ 2) (4 * A ^ 2 + 2)⁻¹, by positivity, by simp, le_inv_of_le_inv₀ (by positivity) (by simp)⟩
  refine ⟨_, good, η, η0, fun U X u ⟨x, deg, M, m, often⟩ => ?_⟩
  obtain ⟨l, _, fine, all⟩ : ∃ l : Filter _, l.NeBot ∧ l ≤ roughPads S f τ η ∧ ∀ᶠ q in l, Q.IsSlim q (T q) p A δ ∧
      Q.FullSides ((M * T q).map red) (X.rank * q.1.rank) q.2 U A p s.1 (2 * s.2) δ ∧ Q.FullSides ((M * T q).map red) (X.rank * q.1.rank) q.2 Uᶜ A p (2 * s.1) s.2 δ :=
    ⟨_, frequently_iff_neBot.1 often, inf_le_left, mem_inf_of_right fun q ⟨g, k, s⟩ =>
      have g := g fun i Λ l => (k i Λ l).trans le
      ⟨g, s _ (g.toIsFlat.mono g.pos.le)⟩⟩
  have k : Computes S f l τ η η⁻¹ := fun X x d Λ m h lt => fine (computes_roughPads S f τ η X x d Λ m h lt)
  have mass := eq_sub_of_add_eq' (Q.mass_add_compl U)
  obtain ⟨⟨a₀, a₁⟩, h⟩ := h k t le small big x m u (by rw [mass]; linarith) all
  obtain ⟨-, h'⟩ := h' (T := T) k t le small big x m u.compl (by rw [compl_compl, mass]; linarith) (by rw [compl_compl]; exact all.mono fun _ h => ⟨h.1, h.2.symm⟩)
  obtain ⟨q, ⟨g, -⟩, h, h'⟩ := (all.and (h.and h')).exists
  have n := m.mul g.lattice
  have := g.degrees 0; have := g.degrees 1
  refine ⟨_, ⟨x.mul g.fixed, ?_, _, n, hasRect_of_rect h n.fibreRank, hasRect_of_rect h' n.fibreRank⟩, ?_⟩
  · rw [mass] at a₀ a₁
    rw [degrees_mul x g.fixed, degrees_mul x g.fixed]
    exact (add_le_add (b := 2 - (Q.above U).mass + ε / 2) (d := 1 + (Q.above U).mass + ε / 2) ((div_le_iff₀ s₁).2 (by linarith))
      ((div_le_iff₀ s₂).2 (by linarith))).trans (by linarith)
  · rw [Surf.cls_mul x g.fixed, dist_self_add_left]
    exact (Surf.nef_cls _).norm_le.trans (by simp only [Surf.cls]; linarith)

end RankTwoForms.Points.Quadrics
