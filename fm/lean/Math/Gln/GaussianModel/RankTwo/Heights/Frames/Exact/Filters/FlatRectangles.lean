import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.FlatProducts
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.NewtonRectangleSidesAdd

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {X Y T : Samp K Q.P} {a b : Fin 2 → ℝ} {γ ε τ : ℝ} {K' : Lin} [Tensor K']

variable (𝓢) in
structure View (X : Samp K Q.P) (φ : Samp K Q.P →* Samp K' Q.P) (Y : Samp K' Q.P) : Prop where
  rank (M) : (φ M).rank = M.rank
  size (M) : (φ M).size = M.size
  rank_eq : Y.rank = X.rank
  le (M) {Λ} : 0 ≤ Λ → (M.map red).hull 𝓢.w Λ ≤ (φ M).hull 𝓢.w Λ
  lo (M) {Λ} : 0 ≤ Λ → ((X * M).map red).hull 𝓢.w Λ ≤ (Y * φ M).hull 𝓢.w Λ
  hi (M) {Λ} : 0 ≤ Λ → (Y * φ M).hull 𝓢.w Λ ≤ (X * M).hull 𝓢.w Λ
  cut {i V c ε} : HasWideGeneratingCuts 𝓢 i V c ε → ∃ L, IsRuler 𝓢 i c ε L ∧ (φ L).HasCut 𝓢.w (φ V.1) (c / (𝓢.w V.1.rank * V.2)) (𝓢.w L.rank) ε

theorem View.fibre : View 𝓢 X ⟨⟨(·.map red), Samp.map_one _⟩, fun _ _ => Samp.map_mul ..⟩ (X.map red) :=
  ⟨by simp, by simp, by simp, by simp, by simp, fun M _ l => by simpa using (X * M).hull_map_le 𝓢.w red l, And.right⟩

theorem View.generic (i : Y.Iso X) : View 𝓢 X (.id _) Y :=
  ⟨by simp, by simp, i.rank_eq, fun M _ l => M.hull_map_le _ _ l, fun M _ l => (Samp.hull_map_le _ _ _ l).trans ((i.mul_right M).hull_eq _ l).ge,
    fun M _ l => ((i.mul_right M).hull_eq _ l).le, And.left⟩

theorem HasPartner.flat_product_bound [Complete K'] [IsRich K'] {i V W p φ} {Y : Samp K' Q.P} (h : HasPartner 𝓢 i V p γ ε (X * W)) (y : View 𝓢 X φ Y) (x : IsAlg 𝓢 X)
    (v : IsAlg 𝓢 V.1) (u : IsAlg 𝓢 W) (g1 : γ ≤ 1) (g : 0 < γ) (p0 : 0 < p) (A : 0 < V.2) (η) (le : ε ≤ η) :
    (Y * φ W).SurvivingShareLE 𝓢.w (φ V.1) ((1 + γ) * p / (𝓢.w V.1.rank * V.2)) (η * (𝓢.w X.rank * 𝓢.w W.rank * 𝓢.w V.1.rank))
      (24 / γ * η * (𝓢.w X.rank * 𝓢.w W.rank)) := by
  obtain ⟨ρ, r, rulers, h⟩ := h
  obtain ⟨L, l, width⟩ := y.cut rulers
  obtain ⟨Z, μ, m, z, block, low, high⟩ := h L l
  have := x.pos; have := u.pos
  have k {M} (m : IsAlg 𝓢 M) := (m.hasRank 𝓢.w).congr (y.rank M)
  refine cut_vanishes_of_degree (width.mono le_rfl r) (((x.hasRank _).congr y.rank_eq).mul (k u)) (k v) (k z) ?_ ?_ ?_ le g1 ⟨g, p0, A, m, by positivity, v.pos, z.pos⟩
  · simpa only [z.mean_mul, map_mul] using block.trans (y.le _ (by positivity))
  · rw [mul_assoc X] at low
    simpa only [x.mean_mul, u.mean_mul, map_mul, mul_assoc] using low.trans (y.lo _ (by positivity))
  · rw [show Y * φ W * φ L * φ Z = Y * φ (W * (Z * L)) by simp only [map_mul]; ac_rfl]
    exact (y.hi _ (by positivity)).trans (by simpa only [mul_assoc, x.mean_mul, u.mean_mul, mul_comm (𝓢.w L.rank)] using high)

variable (𝓢) in
structure HasSides (a : Fin 2 → ℝ) (γ : ℝ) (V V' X : Samp K Q.P × ℝ) : Prop where
  pos : 0 < V.2 ∧ 0 < V'.2 ∧ 0 < X.2
  isRect {K' : Lin} [Tensor K'] [Complete K'] [IsRich K'] {φ} {Y : Samp K' Q.P} : View 𝓢 X.1 φ Y →
    IsRect 𝓢.w Y (φ V.1) (φ V'.1) (𝓢.w X.1.rank) (𝓢.w V.1.rank) (𝓢.w V'.1.rank) ((1 + γ) * a 0 / (𝓢.w V.1.rank * V.2))
      ((1 + γ) * a 1 / (𝓢.w V'.1.rank * V'.2)) ((1 + γ) * (V.2 * V'.2 * X.2)) (24 / γ) (γ / (24 / γ) ^ 6) (4 * γ)

namespace Ready
variable (R : Ready 𝓢) (p : ∀ i, 0 < a i)
include R p

theorem hasSides (g : 0 < γ) (g1 : 4 * γ ≤ 1) : ∀ᶠ V in cuttingBlockFilter 𝓢 0, ∀ᶠ V' in cuttingBlockFilter 𝓢 1, ∀ᶠ X in flats 𝓢 a, HasSides 𝓢 a γ V V' X := by
  have := p 0; have := p 1
  obtain ⟨ε, e, eq⟩ : ∃ ε > 0, γ / (24 / γ) ^ 6 = ε := ⟨_, by positivity, rfl⟩
  obtain ⟨𝒲, m, h⟩ := R.partners p e 0 g
  obtain ⟨𝒲', m', h'⟩ := R.partners p e 1 g
  filter_upwards [h, m', R.flat_cuttingBlockFilter p (show 0 < ε * γ / 4 by positivity), eventually_isCuttingBlock 0 (mul_pos g (p 0))] with V h i' flat v
  filter_upwards [h', m, flat, eventually_isCuttingBlock 1 (mul_pos g (p 1))] with V' h' i flat v'
  filter_upwards [h _ i, h' _ i', flat, eventually_isFlat 0 g] with X h h' ⟨flat, below⟩ ⟨x, k, (low : _ * (a 0 * a 1 * _ * _) ≤ Samp.hull _ _ (a 0 * a 1 * _))⟩
  have A : 0 < V.2 := v.large.trans_lt' (by positivity)
  have A' : 0 < V'.2 := v'.large.trans_lt' (by positivity)
  have := x.pos; have := v.isAlg.pos; have := v'.isAlg.pos
  have fine {c p : ℝ} (h : c ≤ γ * p) (_ : 0 < c := by positivity) : 1 ≤ 4 * γ * ((1 + γ) * p / c) := by rw [← mul_div_assoc, one_le_div ‹_›]; nlinarith
  refine ⟨⟨A, A', k⟩, fun {K' _ _ _ φ Y} y => ⟨by and_intros <;> positivity, ⟨(x.hasRank _).congr y.rank_eq, (v.isAlg.hasRank _).congr (y.rank _),
    (v'.isAlg.hasRank _).congr (y.rank _)⟩, by simp [y.size, v.size, v'.size], ⟨fine v.fine, fine v'.fine⟩, g1, by field_simp; linarith,
    by rw [mul_div_cancel₀ _ (by positivity)]; linarith, eq ▸ h.flat_product_bound y x v.isAlg v'.isAlg (by linarith) g (p 0) A,
    eq ▸ h'.flat_product_bound y x v'.isAlg v.isAlg (by linarith) g (p 1) A', ?_, ?_⟩⟩
  · rw [mul_assoc X.1] at flat below
    rw [mul_assoc Y, ← map_mul, eq]
    refine Samp.multLE_of_hull (Λ := V.2 * V'.2 * X.2) ?_ (lt_mul_left (by positivity) (by linarith))
    grw [← flat.trans (y.lo _ (by positivity)), y.hi _ (by positivity), below _ (by positivity), x.mean_mul, v.isAlg.mean_mul]
    have g1 : γ ≤ 1 := by linarith
    linear_combination ε * γ / 4 * (V.2 * V'.2 * X.2) * (𝓢.w X.1.rank * (𝓢.w V.1.rank * 𝓢.w V'.1.rank)) * g1
  rw [show (1 + γ) * a 0 / (𝓢.w V.1.rank * V.2) * _ * _ = (1 + γ) ^ 3 * (a 0 * a 1 * X.2) by field_simp]
  have lo := y.lo 1 (show 0 ≤ a 0 * a 1 * X.2 by positivity)
  rw [map_one, mul_one, mul_one] at lo
  refine le_trans ?_ (low.trans (lo.trans (Samp.hull_mono _ _ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))))))
  linarith [show 0 ≤ γ ^ 2 * (9 + 11 * γ + 4 * γ ^ 2) * (a 0 * a 1 * X.2 * 𝓢.w X.1.rank) by positivity]

theorem le_hull_mul (q : ∀ i, 0 < b i) (τ : ℝ) (e : 0 < ε) : ∃ 𝒴 ∈ flats 𝓢 b, ∀ᶠ X in flats 𝓢 a, ∀ Y ∈ 𝒴, ∀ F : Samp K.Res Q.P, F.IsSub (Y.1.map red) →
    Y.1.size - F.size ≤ τ * (b 0 * b 1 * Y.2 * 𝓢.w Y.1.rank) → letI μ := (a 0 + b 0) * (a 1 + b 1) * Y.2
    (1 - (τ + ε)) * (μ * (𝓢.w X.1.rank * 𝓢.w Y.1.rank)) ≤ (X.1.map red * F).hull 𝓢.w μ := of_small <| by
  have := p 0; have := p 1; have := q 0; have := q 1; have := R.knives_neBot
  let Λ (θ γ : ℝ) := ((1 + 4 * γ) * b 0 + (1 - θ) * a 0) * ((1 + 4 * γ) * b 1 + (1 - θ) * a 1) * (1 + γ) ^ 3
  filter_upwards [small id 1 one_pos, small (fun θ => (1 - (τ + ε)) * ((a 0 + b 0) * (a 1 + b 1)) - (1 - τ) * Λ θ 0) 0
    (by simp only [Λ]; linarith [show 0 < ε * ((a 0 + b 0) * (a 1 + b 1)) by positivity])] with θ (t1 : θ < 1) near t
  have := sub_pos.2 t1
  refine of_small ?_
  filter_upwards [small (4 * ·) 1 (by simp), small (Λ θ) ((a 0 + b 0) * (a 1 + b 1)) (by simp only [Λ, add_zero, one_pow, mul_one]; gcongr ?_ * ?_ <;> nlinarith),
    small (fun γ => (1 - (τ + ε)) * ((a 0 + b 0) * (a 1 + b 1)) - ((1 - γ - τ) / ((1 + 4 * γ) ^ 2 * (1 + γ) ^ 3) - 8 * γ - 108 * γ / θ ^ 2) * Λ θ γ) 0
      (by simpa using near) (by fun_prop (disch := norm_num))] with γ g1 price near g
  obtain ⟨V, h, k⟩ := ((R.hasSides p g g1.le).and (R.hasSides q g g1.le)).exists
  obtain ⟨V', h, k⟩ := (h.and k).exists
  refine ⟨_, k.and (eventually_isFlat 0 g), h.mono fun X h Y ⟨k, _, _, (flat : _ * (b 0 * b 1 * _ * _) ≤ Samp.hull _ _ (b 0 * b 1 * _))⟩ F i c => ?_⟩
  obtain ⟨_, _, _⟩ := k.pos
  replace h := h.isRect .fibre
  replace k := k.isRect .fibre
  obtain ⟨_, _, _, -⟩ := h.pos
  have := k.pos.1
  have key := k.le_hull (ρ := 1 - (1 - γ - τ) / ((1 + 4 * γ) ^ 2 * (1 + γ) ^ 3)) (h.hasDoubleCut t t1.le) i (by positivity) (by positivity) <| by
    rw [show (1 + 4 * γ) * ((1 + γ) * b 0 / (𝓢.w V.1.rank * V.2)) * _ * _ = (1 + 4 * γ) ^ 2 * (1 + γ) ^ 3 * (b 0 * b 1 * Y.2) by field_simp, sub_sub_cancel,
      mul_assoc _ _ (𝓢.w _), ← mul_assoc (_ / _), div_mul_cancel₀ _ (by positivity)]
    refine le_trans ?_ (Samp.hull_mono _ _ (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith)))))
    linarith [Samp.size_map Y.1 red ▸ i.hull_le_add (w := 𝓢.w) (Λ := b 0 * b 1 * Y.2)]
  rw [show ((1 + 4 * γ) * ((1 + γ) * b 0 / (𝓢.w V.1.rank * V.2)) + _) * _ * _ = Λ θ γ * Y.2 by simp only [Λ]; field_simp] at key
  refine le_trans ?_ (key.trans (Samp.hull_mono _ _ (by gcongr)))
  linear_combination Y.2 * (𝓢.w X.1.rank * 𝓢.w Y.1.rank) * near.le

end Ready
end RankTwoForms.Heights.ExactFrameFilter
