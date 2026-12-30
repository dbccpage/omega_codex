import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Units.PointComparison
import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Units.Columns

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {V : Fin 2 → Samp K Q.P × ℝ} {a b c c' : Fin 2 → ℝ} {H ε δ : ℝ} {B N M : Space K Q.P} {G : K.Sub Unit}

theorem share_inf_source (n : N.Valid) (m : M.Valid) (d : Disjoint N.sites M.sites) (l : G ≤ N.source) (o : On M.sitesᶜ G) (v e) :
    (N * M).share v e (lat (G ⊓ M.source)) = N.share v e (lat G) := by
  rw [← lat_mul_lat (by sites [m.source_on]), Space.share_mul_right n m d v e (lies_lat.2 o) (lat_mono l).within]

theorem IsHalf.share (b : IsHalf B) (n : N.Valid) (d : Disjoint N.sites B.sites) (l : G ≤ N.source) (o : On B.sitesᶜ G) (v e) :
    (B * N).share v e (lat G) = N.share v e (lat G) := by rw [← share_inf_source n b.valid d l o, b.source_eq, inf_top_eq, mul_comm]

theorem Cuttable.exists_isRel (h : Cuttable 𝓢 V b H ε N.toSample₂) (𝒦 : Knives V c c') (n : N.Valid) (d : Disjoint N.sites 𝒦.sites) (m : Fin 2 → ℕ) (j : ℕ) {U} (u : U ⊆ 𝒦.U 1)
    (i : ∀ k, 𝒦.g 0 (k + j) '' (𝒦.M 0).sites ⊆ U) (l : ∀ i, m i * ((𝒦.M i).rank * (V i).2) ≤ b i) :
    ∃ J, 𝒦.IsRel 𝓢.w ε N J ∧ On (N.sites ∪ U ∪ (𝒦.M 1).sites) (J 1) ∧
      (1 - ε) * H ≤ N.share 𝓢.w (fun _ => H) (lat (cut (𝒦.g 1) (J 1) (.range (m 1)) (cut (fun k => 𝒦.g 0 (k + j)) (J 0) (.range (m 0)) N.source))) := by
  have s := 𝒦.spare_union d 1
  obtain ⟨J, o, o', r, g⟩ := h N 𝒦.M ![fun k => 𝒦.g 0 (k + j), 𝒦.g 1] m U n rfl (fun i => ⟨𝒦.valid i, 𝒦.sample_eq i, l i⟩) (𝒦.countable.mono (by sites [𝒦.subset 1 0]))
    (by intros; exact i _) (by simpa [𝒦.zero] using (𝒦.spare_union d 0).comp (add_left_injective j)) (s.of_disjoint (by sites [s.disjoint]) fun k => by sites [s.shared k])
  exact ⟨J, ⟨n, d, Fin.forall_fin_two.2 ⟨by sites, by sites⟩, fun i => (r i).2⟩, o', g⟩

theorem ExactFrameFilterProperties.reference (h : ExactFrameFilterProperties 𝓢) (p : 0 < H) (d0 : 0 < δ) (d1 : δ ≤ 1) (pa : ∀ i, δ < a i) : ∀ᶠ V in cuttingBlockFilter 𝓢 0, ∀ᶠ V' in cuttingBlockFilter 𝓢 1,
    ∀ 𝒳 ∈ late 𝓢 a, ∀ (𝒦 : Narrow V V' a δ) (U : Set Site), U.Countable → ∃ X J κ, (X.toSample₂, κ) ∈ 𝒳 ∧ Disjoint U X.sites ∧
      𝒦.IsCut 𝓢.w H (δ + δ) X J ∧ (1 - 2 * δ) * H - 4 * δ ≤ Space.share X 𝓢.g (fun _ => H) (lat (𝒦.double J X)) := by
  have p₀ : ∀ i, 0 < ![a 0 - δ, δ] i := Fin.forall_fin_two.2 ⟨sub_pos.2 (pa 0), d0⟩
  have p₁ : ∀ i, 0 < ![δ, a 1 - δ] i := Fin.forall_fin_two.2 ⟨d0, sub_pos.2 (pa 1)⟩
  filter_upwards [h.cuts p₀ p d0, h.cuts p₁ p d0] with V c₀ c₁
  filter_upwards [c₀, c₁] with V' c₀ c₁ 𝒳 mem 𝒦 U u
  have mul := h.mul p₀ p₁
  rw [show ![a 0 - δ, δ] + ![δ, a 1 - δ] = a by ext i; fin_cases i <;> simp] at mul
  obtain ⟨⟨_, _⟩, o, c₀, ⟨ax, -⟩, mul⟩ := ((h.obeys p₀ d0).and_eventually (c₀.and ((eventually_pos.filter_mono frameFilter_le_pads).and (eventually_curry_iff.1 (mul.eventually mem))))).exists
  obtain ⟨⟨_, κ⟩, o', c₁, ⟨ay, -⟩, mul⟩ := ((h.obeys p₁ d0).and_eventually (c₁.and ((eventually_pos.filter_mono frameFilter_le_pads).and mul))).exists
  obtain ⟨X, x, d, -, rfl⟩ := Space.exists_off ax.rank ax.pos (u.union 𝒦.countable)
  obtain ⟨Y, y, d', -, rfl⟩ := Space.exists_off ay.rank ay.pos ((u.union 𝒦.countable).union x.countable)
  have zero (r : ℝ) : (0 : ℕ) * r ≤ (1 - δ) * δ := by simpa using mul_nonneg (sub_nonneg.2 d1) d0.le
  obtain ⟨J, r, -, g⟩ := c₀.exists_isRel 𝒦 x (by sites) ![𝒦.n 0, 0] 0 subset_rfl 𝒦.one (Fin.forall_fin_two.2 ⟨(𝒦.width 0).2, zero _⟩)
  obtain ⟨W, w, i, off⟩ : ∃ W ⊆ 𝒦.U 1, (∀ k, 𝒦.g 0 (k + 𝒦.n 0) '' (𝒦.M 0).sites ⊆ W) ∧ ∀ k < 𝒦.n 0, Disjoint (𝒦.g 0 k '' (𝒦.M 0).sites) W :=
    ⟨_, Set.iUnion_subset fun _ => 𝒦.one _, Set.subset_iUnion _, fun k l => Set.disjoint_iUnion_right.2 fun _ => (𝒦.spare 0).pairwise (by omega)⟩
  obtain ⟨J', r', on, g'⟩ := c₁.exists_isRel 𝒦 y (by sites) ![0, 𝒦.n 1] (𝒦.n 0) w i (Fin.forall_fin_two.2 ⟨zero _, (𝒦.width 1).2⟩)
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Finset.range_zero, cut_empty, add_zero, ← Knives.cut.eq_1] at g g' on
  have s := 𝒦.spare_union r'.disjoint 1
  have sub := 𝒦.subset 1 0
  have prod (v : Weight Q.P) [v.IsMean] := (Space.le_share_inf (v := v) (S := X.sites ∪ 𝒦.U 1 \ W) (G := 𝒦.cut 0 J X.source) (G' := 𝒦.cut 1 J' Y.source) x y
    Set.subset_union_left (by sites) cut_le cut_le
    (supp_cut (𝒦.spare_union r.disjoint 0).toCopies (r.on_sites 0) (On.inl x.source_on) (by simp [𝒦.zero]) fun k l => by sites [𝒦.one k, off k (Finset.mem_range.1 l)])
    (supp_cut (s.of_disjoint (by sites [s.disjoint]) fun k => by sites [s.shared k]).toCopies on (On.compl y.source_on (by sites)) (by sites)
      fun k _ => by sites [s.shared k, 𝒦.subset 1 k]) p.le).trans <|
    (x.mul y (by sites)).share_mono v (lat_mono (show _ ≤ 𝒦.double (fun i => J i ⊓ Y.source ⊔ J' i ⊓ X.source) (X * Y) from by
      have i := 𝒦.cut_inf_le (i := 0) (J := J) (J' := fun i => J i ⊓ Y.source ⊔ J' i ⊓ X.source) (Y := X.source) (by sites [y.source_on]) le_sup_left le_rfl
      refine le_trans ?_ (𝒦.cut_inf_le (J := J') (by sites [x.source_on]) le_sup_right (inf_le_left.trans i))
      rw [inf_comm _ Y.source, Knives.cut.eq_1 _ 1 J' (_ ⊓ _), cut_inf, inf_comm]
      exact le_inf le_rfl (inf_le_right.trans cut_le))) (fun _ => le_rfl) (lat_mono 𝒦.double_le).within
  refine ⟨X * Y, _, κ, Space.toSample_mul x y (by sites) ▸ mul, by rw [Space.mul_sites]; sites, ⟨r.mul r' (by sites), by linarith [prod 𝓢.w]⟩, ?_⟩
  have k := (x.share_le_gauss_min (Y := lat (𝒦.cut 0 J X.source)) (o.rows (.refl _)) (o.columns (.refl _)) o.sees p.le (lat_mono cut_le)).trans
    (add_le_add_right (show _ ≤ δ + δ from min_le_left ..) _)
  have k' := (y.share_le_gauss_min (Y := lat (𝒦.cut 1 J' Y.source)) (o'.rows (.refl _)) (o'.columns (.refl _)) o'.sees p.le (lat_mono cut_le)).trans
    (add_le_add_right (show _ ≤ δ + δ from min_le_right ..) _)
  linarith [prod 𝓢.g]

theorem ExactFrameFilterProperties.gauss_unit (h : ExactFrameFilterProperties 𝓢) (pa : ∀ i, 0 < a i) (p : 0 < H) (e : 0 < ε) : ∀ᶠ δ in 𝓝[>] 0, ∀ᶠ V in cuttingBlockFilter 𝓢 0, ∀ᶠ V' in cuttingBlockFilter 𝓢 1, ∀ᶠ x in late 𝓢 a,
    ∀ {𝒦 : Narrow V V' a δ} {B X G}, 𝒦.IsSection 𝓢 H δ B X G → X.toSample₂ = x.1 → H - ε ≤ (B * X).share 𝓢.g (fun _ => H) (lat G) := by
  obtain ⟨ζ, (z : 0 < ζ), z₁⟩ := (eventually_mem_nhdsWithin.and (small (fun ζ => H * (ζ + (ζ + ζ) / H)) ε)).exists
  obtain ⟨η, (η0 : 0 < η), η₁⟩ := (eventually_mem_nhdsWithin.and (small (fun η => H * (ζ + (ζ + ζ) / H) + ζ * ζ * η + η) ε)).exists
  filter_upwards [eventually_mem_nhdsWithin, h.covered pa z p (mul_pos (mul_pos z z) η0), small id 1 one_pos, eventually_all.2 fun i => small id (a i) (pa i),
    small (fun δ => H * (ζ + (ζ + ζ) / H) + ζ * ζ * η + η + (2 * H + 4) * δ) ε] with δ δ0 cover δ₁ δ₂ δ₃
  filter_upwards [cover, h.reference p δ0 δ₁.le δ₂] with V cover ref
  filter_upwards [cover, ref] with V' ⟨𝒳, mem, cover⟩ ref
  filter_upwards [mem] with x m 𝒦 B X G s same
  obtain ⟨U, u, o, -⟩ := Sys.exists_sites G G
  have b := s.half.valid; have ⟨_, r, _⟩ := s.cut
  have c := (b.countable.union r.valid.countable).union u
  obtain ⟨Y, J, _, m', d, r', gen⟩ := ref 𝒳 mem 𝒦 _ c
  obtain ⟨⟨_, κ⟩, obeys, ⟨alg, (κ0 : 0 < κ)⟩, bal, cover⟩ := ((h.obeys (fun _ => z) z).and_eventually
    ((eventually_pos.filter_mono frameFilter_le_pads).and ((eventually_balanced p z).and (cover _ m' _ m)))).exists
  obtain ⟨T, t, dT, -, rfl⟩ := Space.exists_off alg.rank alg.pos ((c.union r'.valid.countable).union 𝒦.countable)
  have := s.disjoint; have := r.disjoint; have := r'.on_double
  have eq := s.half.share (G := 𝒦.double J Y) r'.valid (by sites) 𝒦.double_le (by sites)
  have s' : 𝒦.IsSection 𝓢 H δ B Y (𝒦.double J Y) := ⟨s.half, by sites, ⟨J, r', le_rfl⟩, by rw [eq]; linarith [r'.generates, mul_pos δ0 p]⟩
  obtain ⟨R, i, w, -, rel, near⟩ := cover s' s t rfl same rfl (by sites) (by sites) (by sites)
  have y := b.mul r'.valid (by sites); have xt := r.valid.mul t (by sites)
  have dy : Disjoint (B * Y).sites (X * T).sites := by simp only [Space.mul_sites]; sites
  have n := y.mul xt dy
  have sh := share_inf_source (b.mul r.valid (by sites)) (r'.valid.mul t (by sites)) (by simp only [Space.mul_sites]; sites) s.le
    (by rw [Space.mul_sites]; sites) 𝓢.g fun _ => H
  have le : lat (G ⊓ (Y * T).source) ≤ (B * X * (Y * T)).lat := lat_mono (inf_le_inf_right _ s.le)
  rw [mul_mul_mul_comm] at sh le
  rw [mul_assoc (B * Y)] at i w rel near
  have key := (Space.le_len_inf y xt dy (by
    rw [Space.toSample_mul r.valid t (by sites), mul_comm]
    exact (t.balancedAt_gauss (obeys.rows (.refl _)) obeys.sees bal p (by positivity)).mul (r.valid.hasRank _) p (by positivity) r.valid.rank_pos.le) s'.le
    (by rw [Space.mul_sites]; sites) p (show 0 ≤ ζ * ζ * κ by positivity) (sup_le le i) (by within) (v := 𝓢.g) (η := ζ + (ζ + ζ) / H)).trans
      (near.trans_eq (show _ = ζ * ζ * κ * (B * Y * (X * T)).rank * η by ring))
  replace key := le_of_mul_le_mul_left key (mul_pos (by positivity) n.rank_pos)
  rw [eq] at key
  linarith [n.share_sup_le 𝓢.g (fun _ => H) (lat (G ⊓ (Y * T).source)) R]

end RankTwoForms.Heights.ExactFrameFilter
