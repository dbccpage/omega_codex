import Gln.GaussianModel.RankTwo.Heights.Frames.Exact.Filters.Units.GaussPointUnit
import Gln.GaussianModel.RankTwo.Heights.Frames.GeneralSections
import Gln.GaussianModel.RankTwo.Heights.CompleteSystems.Basic

noncomputable section
namespace RankTwoForms.Heights.ExactFrameFilter
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Points Component ValuedField RankTwoForms.Heights.Complete

variable {Ω K : Lin} [Tensor Ω] [Complete Ω] [Tensor K] [ValuedField K] {S : GenericSurface Ω} {f : SitedFieldEmbedding S.const.lin K} {Q : Sample S f}
  {𝓢 : Surface K Q.P} {a b H ε δ ζ : ℝ} {B X : Space K Q.P} {U : Set Site}

theorem exists_isHalf (z : Q.P) (u : U.Countable) : ∃ B : Space K Q.P, IsHalf B ∧ Disjoint U B.sites := by
  have e : exc ⊤ (Q.value z 1) = 1 / 2 := by norm_num [exc, Q.rk_value]
  obtain ⟨B, b, d, r, s⟩ := Space.exists_off (X := sampledSystem₂ ⊤ fun _ : Q.P => Q.value z 1) (fun _ => (Samp.rank_sampledSystem ..).trans e) one_half_pos u
  have := b.hasLim
  exact ⟨B, ⟨b, eq_of_le_of_rk_le le_top (by simpa [Space.toSample₂] using (congrArg Samp.size s).ge), r, _, r ▸ e, s⟩, d⟩

theorem Cuttable.exists_isSection {V c c' a} (h : Cuttable 𝓢 V a H δ X.toSample₂) (𝒦 : Knives V c c') (wide : c' ≤ a) (F : 𝓢.Fits Q) (alg : IsAlg 𝓢 X.toSample₂) (x : X.Valid) (b : IsHalf B)
    (u : U.Countable) (d : Disjoint X.sites 𝒦.sites) (dB : Disjoint B.sites (X.sites ∪ 𝒦.sites)) (dU : Disjoint (B.sites ∪ X.sites ∪ 𝒦.sites) U) (p : 0 < H)
    (d0 : 0 < δ) (d1 : δ ≤ 1 / 2) : ∃ G, 𝒦.IsSection 𝓢 H δ B X G ∧ On Uᶜ G ∧ rk G = (B * X).rank := by
  obtain ⟨J, r, -, (g : _ ≤ X.share _ _ (lat (𝒦.double J X)))⟩ := h.exists_isRel 𝒦 x d 𝒦.n 0 subset_rfl 𝒦.one fun i => (𝒦.width i).2.trans (wide i)
  have n := b.valid.mul x (by sites)
  have := n.hasLim; have := x.hasLim; have o := r.on_double
  have i : 𝒦.double J X ≤ (B * X).source := le_inf (b.source_eq ▸ le_top) 𝒦.double_le
  obtain ⟨Z, rank, const⟩ := b.const
  have : (sampledSystem₂ (B * X).source (B * X).kernel).HasMeanExchangeableKernel 𝓢.w := by
    rw [← Space.toSample₂, Space.toSample_mul b.valid x (by sites), const]; exact ((isAlg_const 𝓢 (rank ▸ b.valid.rank_pos)).mul alg).old F
  have : 𝓢.w.IsMeanExchangeable fun z => 𝒦.double J X ⊓ (B * X).kernel z := Samp.sampled_old_iff_old_inf.1 (Samp.isSub_sampled_of_le i).old
  have room : (B * X).rank ≤ rk (𝒦.double J X) := by
    have := (x.generates 𝒦.double_le g p d0.le).le_mean.trans ((Samp.mean_rank_sampled ..).trans_le (𝓢.w.share_le_rk ..))
    rw [Weight.IsMean.mass_eq] at this
    rw [Space.mul_rank, b.rank_eq]; linarith [mul_le_mul_of_nonneg_right d1 x.rank_pos.le]
  obtain ⟨G, l, on, k, q⟩ := exists_section 𝓢.w (𝒦.double J X) (B * X).kernel (n.countable.union 𝒦.countable) u dU (by rw [Space.mul_sites]; sites)
    (fun z => On.inl (n.kernel_on z)) (fun z => n.rank_eq z ▸ by gcongr) n.rank_pos.le room (mul_pos d0 n.rank_pos)
  refine ⟨G, ⟨b, dB, ⟨J, ⟨⟨x, d, r.on_sites, fun i => (r.share i).trans (mul_le_mul_of_nonneg_right (by linarith) (mul_pos x.rank_pos (𝒦.valid i).rank_pos).le)⟩,
    by linarith [mul_pos d0 p]⟩, l⟩, ?_⟩, on, k⟩
  replace l := lat_mono l; replace i : _ ≤ (B * X).lat := lat_mono i
  have := (𝓢.w.lenShare_mono (B := fun z => (B * X).vanish (fun _ => H) z ⊔ lat G) (C := fun z => lat G ⊔ vanish (lat (𝒦.double J X)) (B * X).kernel (fun _ => H) z)
    (X := lat (𝒦.double J X)) (fun z => sup_le le_sup_right (le_sup_of_le_left (vanish_mono i (fun _ => le_rfl) fun _ => le_rfl))) le_rfl).trans (q H p.le)
  rw [n.lenShare_quot _ l fun _ => H, b.share x (by sites) 𝒦.double_le (by sites), ← mul_assoc, mul_comm] at this
  linarith [le_of_mul_le_mul_right this n.rank_pos, mul_pos d0 p]

theorem Covered.both {X' G G'} {T : Frame K Q.P} (h : Covered 𝓢 H (ε / 4) T.κ B X X' T.toSpace G G') (h' : Covered 𝓢 H (ε / 4) T.κ B X' X T.toSpace G' G)
    (b : B.Valid) (x : X.Valid) (x' : X'.Valid) (t : T.Valid) (_ : Disjoint X.sites X'.sites) (_ : Disjoint B.sites (X.sites ∪ X'.sites))
    (_ : Disjoint (B.sites ∪ X.sites ∪ X'.sites) T.sites) (l : G ≤ (B * X).source) (l' : G' ≤ (B * X').source) (on : On (X'.sites ∪ T.sites)ᶜ G)
    (on' : On (X.sites ∪ T.sites)ᶜ G') (e : 0 < ε) : letI N := (B * X * X') • T
    ∃ R ≤ N.lat, N.lat ≲ R ∧ N.defect 𝓢 H H R ≤ ε ∧ N.len (lat G * (X'.lat * T.lat)) (lat G' * (X.lat * T.lat) ⊔ R) ≤ ε ∧
      N.len (lat G' * (X.lat * T.lat)) (lat G * (X'.lat * T.lat) ⊔ R) ≤ ε := by
  obtain ⟨R, i, w, sw, sg, near⟩ := h
  obtain ⟨R', i', w', sw', sg', near'⟩ := h'
  rw [mul_right_comm B] at i' w' sw' sg' near'
  have n := ((b.mul x (by sites)).mul x' (by rw [Space.mul_sites]; sites)).mul t.1 (by simp only [Space.mul_sites]; sites)
  have d : Disjoint X.sites T.sites := by sites
  have d' : Disjoint X'.sites T.sites := by sites
  have eq {X : Space K Q.P} {G} (x : X.Valid) (d : Disjoint X.sites T.sites) (o : On (X * T.toSpace).sitesᶜ G) : lat G * (X.lat * T.lat) = lat (G ⊓ (X * T.toSpace).source) := by
    rw [← Space.lat_mul x t.1 d]; exact lat_mul_lat (On.indep o (x.mul t.1 d).source_on disjoint_compl_left)
  rw [eq x' d' on, eq x d on']
  have le := sup_le i i'
  have sum (v : Weight Q.P) := n.share_sup_le v (fun _ => H) R R' le.within (.const H)
  have up {Y Z J} (y : Y ≤ (B * X * X' * T.toSpace).source) (j : J ≤ R ⊔ R') (w : (B * X * X' * T.toSpace).lat ≲ J)
      (h : len (lat Y) (Z ⊔ J) ≤ ε / 4 * (T.κ * (B * X * X' * T.toSpace).rank)) : ((B * X * X') • T).len (lat Y) (Z ⊔ (R ⊔ R')) ≤ ε :=
    ((div_le_iff₀ (mul_pos t.κ_pos n.rank_pos)).2
      ((len_mono le_rfl (sup_le_sup_left j Z) (((lat_mono y).within.trans w).trans le_sup_right.within)).trans h)).trans (by linarith only [e])
  refine ⟨R ⊔ R', le, w.trans le_sup_left.within, (add_le_add (sum 𝓢.w) (sum 𝓢.g)).trans (by linarith only [sw, sg, sw', sg']),
    up ((inf_le_inf_right _ l).trans_eq ?_) le_sup_left w near, up ((inf_le_inf_right _ l').trans_eq ?_) le_sup_right w' near'⟩
  · rw [← Space.mul_source, ← mul_assoc]
  · rw [← Space.mul_source, ← mul_assoc, mul_right_comm B]

theorem ExactFrameFilterProperties.units (h : ExactFrameFilterProperties 𝓢) (pa : 0 < a) (pb : 0 < b) (p : 0 < H) (e : 0 < ε) (z : 0 < ζ) :
    ∃ 𝒳 ∈ copies (late 𝓢 ![b, a]), ∀ X ∈ 𝒳, ∀ X' ∈ 𝒳, Disjoint X.sites X'.sites →
    ∀ U : Set Site, U.Countable → ∃ (B : Space K Q.P) (g g' : _), B.Valid ∧ Disjoint B.sites (U ∪ (X.sites ∪ X'.sites)) ∧
      (B • X).IsUnit 𝓢 (B.sites ∪ X.sites) H ε g ∧ (B • X').IsUnit 𝓢 (B.sites ∪ X'.sites) H ε g' ∧
      ∀ᶠ T in copies (late 𝓢 ![ζ, ζ]), Disjoint (B.sites ∪ (X.sites ∪ X'.sites)) T.sites →
        let N := (B * X.toSpace * X'.toSpace) • T
        ∃ R ≤ N.lat, N.lat ≲ R ∧ N.defect 𝓢 H H R ≤ ε ∧ N.len (lat g * (X'.lat * T.lat)) (lat g' * (X.lat * T.lat) ⊔ R) ≤ ε ∧
          N.len (lat g' * (X.lat * T.lat)) (lat g * (X'.lat * T.lat) ⊔ R) ≤ ε := by
  replace pa : ∀ i, 0 < ![b, a] i := Fin.forall_fin_two.2 ⟨pb, pa⟩
  rw [show ![ζ, ζ] = fun _ => ζ from funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)]
  generalize ![b, a] = a at pa
  have e4 : 0 < ε / 4 := by positivity
  obtain ⟨δ, (d0 : 0 < δ), d1, d2, d3, cover, gauss⟩ := (eventually_mem_nhdsWithin.and <| (small id (1 / 2) one_half_pos).and <| (small (3 * H * ·) (ε / 4)).and <|
    (Filter.eventually_all.2 fun i => small (fun δ => δ - (1 - δ) * (a i - δ)) 0 (by simpa using pa i)).and <| (h.covered pa z p e4).and (h.gauss_unit pa p e4)).exists
  have := h.knives_neBot
  obtain ⟨V, v, cover, gauss, cuts⟩ := ((eventually_isCuttingBlock 0 d0).and (cover.and (gauss.and (h.cuts pa p d0)))).exists
  obtain ⟨V', v', ⟨𝒳, mem, cover⟩, gauss, cuts⟩ := ((eventually_isCuttingBlock 1 d0).and (cover.and (gauss.and cuts))).exists
  replace v : ∀ i, IsCuttingBlock 𝓢 i δ (![V, V'] i).1 (![V, V'] i).2 := Fin.forall_fin_two.2 ⟨v, v'⟩
  refine ⟨_, eventually_valid.and (tendsto_pair.eventually (gauss.and (cuts.and ((tendsto_fst_under.eventually eventually_isAlg).and mem)))),
    fun X ⟨x, gauss, cuts, alg, m⟩ X' ⟨x', gauss', cuts', alg', m'⟩ d U u => ?_⟩
  replace u := u.union (x.countable.union x'.countable)
  obtain ⟨𝒦, d𝒦⟩ : ∃ 𝒦 : Narrow V V' a δ, _ := exists_cuttingBlockFilter u (fun i => (v i).isAlg.rank) (fun i => (v i).size) (fun i => (v i).isAlg.pos)
    (fun i => (inv_pos.2 d0).trans_le (v i).large) (fun i => by linarith [d3 i]) fun i => by linarith [(v i).fine]
  obtain ⟨B, b, dB⟩ := exists_isHalf (nonempty_of_neBot 𝓢.w.ae).some (u.union 𝒦.countable)
  have wide (i) : (1 - δ) * (a i - δ) ≤ (1 - δ) * a i := mul_le_mul_of_nonneg_left (by linarith) (by linarith [show δ < _ from d1])
  obtain ⟨G, s, o, r⟩ := Cuttable.exists_isSection cuts 𝒦 wide h.fits alg x.1 b (u.mono (Set.sdiff_subset (t := X.sites))) (by sites) (by sites) (by sites) p d0 d1.le
  obtain ⟨G', s', o', r'⟩ := Cuttable.exists_isSection cuts' 𝒦 wide h.fits alg' x'.1 b (u.mono (Set.sdiff_subset (t := X'.sites))) (by sites) (by sites) (by sites) p d0 d1.le
  obtain ⟨W, w, k, k'⟩ := Sys.exists_sites G G'
  refine ⟨{ B with sites := B.sites ∪ 𝒦.sites ∪ W \ (U ∪ (X.sites ∪ X'.sites)) }, G, G', ?_⟩
  have c := (b.valid.countable.union 𝒦.countable).union (w.mono (Set.sdiff_subset (t := U ∪ (X.sites ∪ X'.sites))))
  refine ⟨⟨c, On.inl (On.inl b.valid.source_on), fun z => On.inl (On.inl (b.valid.kernel_on z)), b.valid.rank_eq, b.valid.rank_pos⟩, by dsimp only; sites,
    ⟨c.union x.countable, subset_rfl, by dsimp only; sites, s.le, r, le_trans (by linarith) (add_le_add s.generates (gauss s rfl :))⟩,
    ⟨c.union x'.countable, subset_rfl, by dsimp only; sites, s'.le, r', le_trans (by linarith) (add_le_add s'.generates (gauss' s' rfl :))⟩, ?_⟩
  filter_upwards [eventually_valid, tendsto_pair.eventually (cover _ m _ m'), tendsto_pair.eventually (cover _ m' _ m)] with T t cover cover' dT
  have on : On (X'.sites ∪ T.sites)ᶜ G := by sites
  have on' : On (X.sites ∪ T.sites)ᶜ G' := by sites
  exact ((cover s s' t.1 rfl rfl rfl d (by sites) on').both (cover' s' s t.1 rfl rfl rfl d.symm (by sites) on) b.valid x.1 x'.1 t d (by sites) (by sites)
    s.le s'.le on on' e :)

end RankTwoForms.Heights.ExactFrameFilter
