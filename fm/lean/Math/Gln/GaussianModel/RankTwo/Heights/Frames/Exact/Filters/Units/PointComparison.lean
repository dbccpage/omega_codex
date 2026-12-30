import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Units.DoubleCuts
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Basic
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Generic.AlgebraicLattices

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  (𝓢 : Surface K Q.P) {a : Fin 2 → ℝ} {H η ζ : ℝ}

structure IsHalf (B : Space K Q.P) : Prop where
  valid : B.Valid
  source_eq : B.source = ⊤
  rank_eq : B.rank = 1 / 2
  const : ∃ Z : K.Sub Unit, exc ⊤ Z = B.rank ∧ B.toSample₂ = sampledSystem₂ ⊤ fun _ => Z

def Covered (H η κ : ℝ) (B X X' T : Space K Q.P) (G G' : K.Sub Unit) : Prop := letI N := B * X * X' * T
  ∃ R ≤ N.lat, N.lat ≲ R ∧ N.share 𝓢.w (fun _ => H) R ≤ η ∧ N.share 𝓢.g (fun _ => H) R ≤ η ∧
    len (lat (G ⊓ (X' * T).source)) (lat (G' ⊓ (X * T).source) ⊔ R) ≤ η * (κ * N.rank)

abbrev Narrow (V V' : Samp K Q.P × ℝ) (a : Fin 2 → ℝ) (δ : ℝ) := Knives ![V, V'] (fun i => (1 - δ) * (a i - δ) - δ) fun i => (1 - δ) * (a i - δ)

structure Knives.IsSection {V c c'} (𝒦 : Knives (K := K) (P := Q.P) V c c') (H δ : ℝ) (B X : Space K Q.P) (G : K.Sub Unit) : Prop where
  half : IsHalf B
  disjoint : Disjoint B.sites (X.sites ∪ 𝒦.sites)
  cut : ∃ J, 𝒦.IsCut 𝓢.w H (δ + δ) X J ∧ G ≤ 𝒦.double J X
  generates : (1 - 3 * δ) * H ≤ (B * X).share 𝓢.w (fun _ => H) (lat G)

variable {𝓢}

theorem Knives.IsSection.le {V c c' δ B X G} {𝒦 : Knives V c c'} (s : 𝒦.IsSection 𝓢 H δ B X G) : G ≤ (B * X).source :=
  have ⟨_, _, l⟩ := s.cut; le_inf (s.half.source_eq ▸ le_top) (l.trans 𝒦.double_le)

theorem ExactFrameFilterProperties.covered (h : ExactFrameFilterProperties 𝓢) (pa : ∀ i, 0 < a i) (z : 0 < ζ) (p : 0 < H) (e : 0 < η) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ V in cuttingBlockFilter 𝓢 0, ∀ᶠ V' in cuttingBlockFilter 𝓢 1, ∃ 𝒳 ∈ late 𝓢 a, ∀ x ∈ 𝒳, ∀ x' ∈ 𝒳, ∀ᶠ t in late 𝓢 fun _ => ζ,
      ∀ {𝒦 : Narrow V V' a δ} {B X X' T G G'}, 𝒦.IsSection 𝓢 H δ B X G → 𝒦.IsSection 𝓢 H δ B X' G' → T.Valid → X.toSample₂ = x.1 → X'.toSample₂ = x'.1 → T.toSample₂ = t.1 →
        Disjoint X.sites X'.sites → Disjoint (B.sites ∪ X.sites ∪ X'.sites ∪ 𝒦.sites) T.sites → On (X.sites ∪ T.sites)ᶜ G' → Covered 𝓢 H η t.2 B X X' T G G' := by
  set μ := (a 0 + ζ) * (a 1 + ζ)
  have μ0 : 0 < μ := mul_pos (add_pos (pa 0) z) (add_pos (pa 1) z)
  obtain ⟨ξ, (ξ0 : 0 < ξ), ξ₁, ξ₂⟩ := (eventually_mem_nhdsWithin.and ((small (H * ·) η).and (small (2 * H * μ * ·) η))).exists
  let c (δ : ℝ) (i) := (1 - δ) * (a i - δ) - δ
  let D (δ : ℝ) := (a 0 + a 0 + ζ + δ) * (a 1 + a 1 + ζ + δ) - (1 - 20 * δ) * (3 * c δ 0 * c δ 1 + ζ * (c δ 0 + c δ 1)) + 4 * δ * (2 * μ / ξ)
  have D0 : D 0 = μ := by simp only [D, c, μ]; ring
  filter_upwards [eventually_mem_nhdsWithin, small D (2 * μ) (by linarith), small (3 * ·) ξ,
    small (fun δ => H * (D δ - (1 - 2 * ξ - δ) * μ)) η (by rw [D0]; linarith)] with δ (δ0 : 0 < δ) δ₁ δ₂ δ₃
  have δ4 : 0 < δ + δ + (δ + δ) := by positivity
  filter_upwards [h.mul_cuttingBlock 0 (fun _ => z) one_pos δ4, h.mul_cuttingBlocks (fun _ => z) one_pos δ4] with V b₀ b₂
  filter_upwards [h.mul_cuttingBlock 1 (fun _ => z) one_pos δ4, b₂] with V' b₁ b₂
  have up := (tendsto_mul_under (𝓢 := 𝓢) (a := a) fun i => (pa i).le).comp (tendsto_fst_under.prodMap tendsto_fst_under) |>.eventually <| eventually_curry_iff.1 <|
    (tendsto_mul_pads (a := a + a) fun _ => z.le).eventually (eventually_absorbs (y := fun i => a i + a i + ζ + δ) {1} δ4 fun _ => lt_add_of_pos_right _ δ0)
  have lo := eventually_curry_iff.1 ((h.mul pa fun _ => z).eventually (eventually_balanced p δ0))
  refine eventually_prod_self_iff.1 ((up.and (lo.prod_inl _)).mono fun ⟨⟨x, _⟩, x', _⟩ ⟨up, lo⟩ => ?_)
  filter_upwards [up.filter_mono frameFilter_le_pads, lo, b₀, b₁, b₂]
  rintro ⟨_, κ⟩ up lo b₀ b₁ b₂ 𝒦 B X X' T G G' s s' t rfl rfl rfl d dT o
  replace up : Absorbs 𝓢 _ _ _ (X.toSample₂ * X'.toSample₂ * T.toSample₂) κ := up
  obtain ⟨J, r, l⟩ := s.cut
  obtain ⟨J', r', l'⟩ := s'.cut
  obtain ⟨Z, rank, const⟩ := s.half.const
  have := s.disjoint; have := s'.disjoint; have κ0 := up.pos; have b := s.half.valid; have := b.rank_pos
  have x := r.valid.mul r'.valid d
  have y := b.mul t (by sites)
  have dy : Disjoint (X * X').sites (B * T).sites := by simp only [Space.mul_sites]; sites
  have n := x.mul y dy
  have := n.hasLim; have := n.rank_pos
  have eT := Space.toSample_mul b t (by sites)
  have eN : (X * X' * (B * T)).toSample₂ = (sampledSystem₂ ⊤ fun _ => Z) * (X.toSample₂ * X'.toSample₂ * T.toSample₂) := by
    rw [Space.toSample_mul x y dy, eT, Space.toSample_mul r.valid r'.valid d, const, mul_left_comm]
  have base : Knives.IsBase 𝓢.w ![V, V'] (δ + δ + (δ + δ)) ζ κ (B * T).toSample₂ := by
    have : 0 < V.2 := 𝒦.pos 0
    have : 0 < V'.2 := 𝒦.pos 1
    refine ⟨z, κ0, Fin.forall_fin_two.2 ⟨?_, ?_⟩, ?_⟩ <;> simp only [eT, mul_assoc B.toSample₂] <;> rw [mul_comm B.toSample₂]
    exacts [b₀.mul (b.hasRank _), b₁.mul (b.hasRank _), b₂.mul (b.hasRank _)]
  obtain ⟨C, le, i, i', hull⟩ := r.exists_common (d := (a 0 + a 0 + ζ + δ) * (a 1 + a 1 + ζ + δ)) r' p (by positivity) (by positivity) y d
    (by rw [Space.mul_sites]; sites) base fun Λ l => by
      rw [eN, Samp.hull_const_mul .., rank]
      grw [up.hull_le (by simp) (fun i => by linarith [pa i]) l, (((r.valid.hasRank _).mul (r'.valid.hasRank _)).mul (t.hasRank _)).mean_eq]
      simp only [Space.mul_rank, Weight.IsMean.mass_eq]; exact le_of_eq (by ring)
  obtain ⟨R, m⟩ : ∃ R, 𝓢.w.IsMinimiser (2 * μ / ξ * κ) C (X * X' * (B * T)).kernel R := ⟨_, 𝓢.w.isMinimiser ..⟩
  replace hull : 𝓢.w.hull (2 * μ / ξ * κ) C _ ≤ D δ * κ * (X * X' * (B * T)).rank := (hull _ (by positivity)).trans_eq (by simp only [D, c]; ring)
  have dim := m.corank_le_hull.trans hull
  have sw : 𝓢.w.share (X * X' * (B * T)).kernel R ≤ ξ * (X * X' * (B * T)).rank :=
    le_of_mul_le_mul_left (m.mul_share_le.trans (by grw [hull, δ₁.le]; exact le_of_eq (by field_simp))) (by positivity)
  have alg : IsAlg 𝓢 (X * X' * (B * T)).toSample₂ := eN ▸ (isAlg_const 𝓢 (rank ▸ b.rank_pos)).mul up.isAlg
  have sg := (IsAlg.share_eq alg h.fits (m.le.trans le)).trans_le sw
  have share (v : Weight Q.P) (k : v.share (X * X' * (B * T)).kernel R ≤ ξ * (X * X' * (B * T)).rank) :=
    (n.share_rel_le v R (fun _ => le_rfl) p.le).trans (show _ ≤ η by grw [k, mul_div_cancel_right₀ _ n.rank_pos.ne', ξ₁.le])
  rw [Space.mul_source _ (B * T), Space.mul_source B, s.half.source_eq, top_inf_eq] at i i'
  rw [Covered, show B * X * X' * T = X * X' * (B * T) by ac_rfl]
  refine ⟨_, Space.zero_le _ H R, ⟨H, le_sup_right⟩, share _ sw, share _ sg, ?_⟩
  rw [show X * X' * (B * T) = B * X' * (X * T) by ac_rfl] at sw dim le ⊢
  refine (len_mono (lat_mono ((inf_le_inf_right _ l).trans i)) le_rfl ((lat_mono le).within.trans ⟨H, le_sup_of_le_right le_sup_right⟩)).trans <|
    (Space.len_le_of_rankModulo (η := δ) (μ := μ * κ) (b.mul r'.valid (by sites)) (r.valid.mul t (by sites)) (by simp only [Space.mul_sites]; sites)
      (by rwa [Space.toSample_mul r.valid t (by sites)]) s'.le o p (by positivity) (le_trans (by gcongr) s'.generates) ((inf_le_inf_right _ l').trans i') le dim sw).trans ?_
  linarith [mul_le_mul_of_nonneg_right δ₃.le (mul_pos κ0 ((show X * X' * (B * T) = B * X' * (X * T) by ac_rfl) ▸ n.rank_pos)).le]

end RankTwoForms.Heights.ExactFrameFilter
