import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.TileMultiplicity
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Main

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology RankTwoForms RankTwoForms.ValuedField Fibre Finset
open scoped NNReal ENNReal Pointwise

variable [Datum] {Z : Flow} {K : Lin} [Tensor K] [Complete K] {W : Weil Z} {σ : Action Z K} {𝓜 : Model W σ} {R : 𝓜.S.Laws} {k : Kernel R}

theorem eventually_affine_sq_lt_quadratic (c L : ℝ) : ∀ᶠ q : ℝ in atTop, (108 / 100 * q + c) ^ 2 < 9 / 5 * (3 / 4 * q ^ 2 * (99 / 100) - L * q) := by
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop (20 * c ^ 2), eventually_ge_atTop (10 * (216 / 100 * c + 9 / 5 * L))] with q a b d
  nlinarith

theorem Sharp.frequently_not_twin (s : Sharp k) (sep : 𝓜.Separated) {U : Set Gt} (u : U ∈ 𝓝 1) : ∃ (𝒜 : Accuracy R) (k' : Kernel R), ∃ V₁ ⊆ U,
    ∃ V ∈ 𝓝 (1 : Gt), ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V) (𝒟), IsCompact 𝒟 → ∀ η > 0,
      ∃ᶠ q in usual x V ⊓ 𝓟 {q | q.2.1 ∈ s.range}, ¬HasTwin 𝓢 𝒜 k' V₁ 𝒟 η (𝓢.cm q.2.2) := by
  classical
  obtain ⟨𝒜, V₀, v₀, simple⟩ := s.eventually_simple sep
  obtain ⟨V₁, v₁, small⟩ := exists_mem_subset_iff.2 (inter_mem (inter_mem u integral_mem) (inter_mem (inter_mem v₀ (interior_mem_nhds.2 𝓜.S.nhd_mem))
    (eventually_forall_dist 𝒜.compact (div_pos 𝒜.pos four_pos))))
  obtain ⟨𝒯, tile, V, v, many⟩ := tiles v₁
  obtain ⟨O, o, fine⟩ := 𝒜.half.exists_fine
  obtain ⟨k', sub, sep⟩ := exists_separating R sep (inter_mem v o)
  obtain ⟨C, simple⟩ := simple V v k'
  refine ⟨𝒜, k', V₁, fun _ m => (small m).1.1, V, v, ?_⟩
  filter_upwards [sep, simple, eventually_path (fine k' fun _ m => (sub m).2), Place.tendsto_p.eventually (many s.Ψ s.support)]
    with x sep simple fine many 𝓢 M 𝒟 compact η pos twins
  let y₀ := 𝓢.cm (Classical.arbitrary Special).point
  obtain ⟨b, fin, simple⟩ := simple 𝓢 M y₀
  obtain ⟨c, letters⟩ := s.exists_letters 𝓢 y₀
  choose! d finite double using fun χ (m : χ ∈ 𝒯) => exists_tile M (fine 𝓢) (tile χ m).1 (tile χ m).2.2 (fun _ i => (small i).2) compact pos C fin
  obtain ⟨c', extra⟩ := Within.of_finite (𝓢 := 𝓢) (.sum finite)
  obtain ⟨L, few⟩ := eventually_usual.1 (eventually_inf_principal.1 (simple.and (twins.mono fun _ => not_not.1)))
  obtain ⟨n, few, ⟨t, χ, γ, per, apart, many⟩, long⟩ := (few.and ((many x.𝒟.emb x.s x.v x.isAt x.integral x.selects).and
    (x.tendsto_degree.eventually (eventually_affine_sq_lt_quadratic (c + c' + c') (L * ∑ χ ∈ 𝒯, χ.area))))).exists
  obtain ⟨a, within, order⟩ := letters n
  replace within := (within.add extra).add extra
  have thin (γ) : s.Ψ γ ∈ Set.Icc 0 1 := ⟨s.Ψ.nonneg γ, by linarith [s.thin γ, s.small]⟩
  let Good (y) := Simple 𝓢 𝒜 k' C b V₀ (fun w => s.order (path 𝓢 w y₀) (x.frobenius ^ n).1) (s.Ψ (G.toGt (γ y))) (𝓢.cm y) ∧ HasTwin 𝓢 𝒜 k' V₁ 𝒟 η (𝓢.cm y)
  have sparse : Sparse V t := fun y m g i j => (apart y m _ j 1 1 (subset_tsupport _ (tile _ (per y m).1).2.1.ne')
    (subset_tsupport _ (tile _ (per _ j).1).2.1.ne') g i (by simp)).symm
  replace few := few {y ∈ t | ¬Good y} (sparse.anti (filter_subset ..)) fun y m => let ⟨m, bad⟩ := mem_filter.1 m
    ⟨γ y, (per y m).2.1, fun h => bad (h (subset_tsupport _ (per y m).2.2.ne'))⟩
  have bad := sum_le_card_nsmul {y ∈ t | ¬Good y} (fun y => s.Ψ (G.toGt (γ y)) ^ 2 * (χ y).area) (∑ χ ∈ 𝒯, χ.area) fun y m =>
    (mul_le_of_le_one_left (χ y).area_nonneg (pow_le_one₀ (thin _).1 (thin _).2)).trans (single_le_sum (by simp) (per y (mem_filter.1 m).1).1)
  choose! g H og oH zero tube mass using fun y (m : y ∈ {y ∈ t | Good y}) =>
    double _ (per y (mem_filter.1 m).1).1 order (thin _) (mem_filter.1 m).2.1 (mem_filter.1 m).2.2
  have room (y) (m : y ∈ {y ∈ t | Good y}) : d (χ y) ≤ ∑ χ ∈ 𝒯, d χ := single_le_sum (fun _ _ => bot_le) (per y (mem_filter.1 m).1).1
  have disjoint : Set.Pairwise ↑({y ∈ t | Good y} : Finset _) fun y y' => H y ⊓ H y' = 0 := by
    refine fun y m y' m' ne => inf_eq_zero_iff.2 fun w b => by_contra fun a => ?_
    obtain ⟨u, i, a⟩ := tube y m w a; obtain ⟨u', i', b⟩ := tube y' m' w b
    replace m := (mem_filter.1 m).1; replace m' := (mem_filter.1 m').1
    rw [𝓢.cm_tr (mem_regular_of_mem_slim k'.isSlim)] at a b
    obtain ⟨g, j, eq⟩ := sep 𝓢 (per y m).2.1.1 (per y' m').2.1.1 u (small ((tile _ (per y m).1).1 i)).1.2 u' (small ((tile _ (per y' m').1).1 i')).1.2
      ((excess_lt_add_of_ord_ne_zero a b).le.trans (by linarith))
    exact ne (apart y m y' m' u u' i i' g j.1 eq)
  have bezout := M.sum_inf_le_volume within.1 order disjoint (fun y m => ⟨(oH y m).mono (room y m), zero y m⟩) (fun y m => (og y m).mono (room y m)) le_rfl
  have good := (sum_le_sum fun y m => mass y m _ within.1 (add_le_add_three le_rfl (room y m) (room y m))).trans (bezout.trans within.volume)
  rw [← mul_sum] at good
  rw [nsmul_eq_mul] at bad
  grw [← s.area, ← sum_filter_add_sum_filter_not t Good, show 6 * n = 3 * n * 2 by ring, pow_mul _ (3 * n)] at many
  linarith [mul_le_mul_of_nonneg_right few (show 0 ≤ ∑ χ ∈ 𝒯, χ.area from sum_nonneg (by simp))]

theorem Kernel.eventually_single (k : Kernel R) (sep : 𝓜.Separated) {O : Set 𝔾} (o : O ∈ 𝓝ˢ k.O) {δ : ℝ} (lt : δ < k.a / 2) :
    ∀ᶠ x in sound W σ, ∀ (𝓢 : Setting 𝓜 x) (_ : Multiplicity 𝓢.V), ∃ 𝒰 : Ultrafilter 𝓢.B.Rat,
      Steady (𝒰 : Filter 𝓢.B.Rat) (𝓢.old k.B) δ ∧ Single 𝓢.ρ (𝒰 : Filter 𝓢.B.Rat) (𝓢.old k.B) δ O := by
  classical
  obtain ⟨s⟩ := k.nonempty_sharp
  obtain ⟨A, a, inside⟩ := compact_open_separated_mul_right k.compact isOpen_interior (subset_interior_iff_mem_nhdsSet.2 o)
  obtain ⟨B, b, mul⟩ := exists_nhds_one_split a
  obtain ⟨U, u, small, compact⟩ := local_compact_nhds (inter_mem b (inv_mem_nhds_one _ b))
  obtain ⟨𝒜, k', V₁, sub, V, v, h⟩ := s.frequently_not_twin sep u
  filter_upwards [h, k.eventually_steady sep s.isCompact_range v lt, k.eventually_translate (𝒜.half.and
    ⟨_, compact.image ((tr 𝓜).continuous k'.B), Set.image_subset_iff.2 fun _ _ => tr_mem_slim k'.isSlim _, k'.a / 60, div_pos k'.pos (by simp)⟩)]
    with x h steady move 𝓢 M
  let l := map (𝓢.cm ·.2.2) (usual x V ⊓ 𝓟 {q | q.2.1 ∈ s.range})
  let S (i : Finset (𝓢.F.Sub Unit) × ℕ) : Set 𝓢.B.Rat :=
    {y | ∀ z : 𝓢.B.Pt, z.gap y (𝓢.old k.B) ≤ δ → ∃ u ∈ O, ∀ C ∈ i.1, z.gap (y.move 𝓢.ρ u) C ≤ 1 / (i.2 + 1)}
  have anti : Antitone fun i => l ⊓ 𝓟 (S i) := fun i j le => inf_le_inf_left _ <| principal_mono.2 fun y h z near =>
    (h z near).imp fun u => .imp_right fun h C m => (h C (le.1 m)).trans (Nat.one_div_le_one_div le.2)
  suffices ∀ i, (l ⊓ 𝓟 (S i)).NeBot by
    obtain ⟨𝒰, le⟩ := @Ultrafilter.exists_le _ _ (iInf_neBot_of_directed' anti.directed_ge this)
    simp only [le_iInf_iff, le_inf_iff, le_principal_iff] at le
    exact ⟨𝒰, fun t ε e => (le (∅, 0)).1 (steady 𝓢 M t ε e), fun t ε e => let ⟨n, lt⟩ := exists_nat_one_div_lt e
      mem_of_superset (le (t, n)).2 fun y h z near => (h z near).imp fun u => .imp_right fun h C m => (h C m).trans lt.le⟩
  refine fun ⟨t, n⟩ => frequently_iff_neBot.1 (frequently_map.2 ((h 𝓢 M _ (((compact.mul k.compact).inv.prod t.finite_toSet.isCompact).image
    (continuous_action 𝓢.ρ.toAction)) (1 / (n + 1)) (by positivity)).mono fun ⟨_, _, y⟩ lone z near => ?_))
  obtain ⟨g, m, near⟩ := move 𝓢 z _ (near.trans_lt lt)
  by_contra! far
  refine lone ⟨z.move 𝓢.ρ g, near.left, fun u i => ⟨near.right _ ⟨u, sub i, rfl⟩, fun u' i' => ?_⟩⟩
  have inv : g⁻¹ ∈ k.O := by rwa [← Set.mem_inv, Kernel.O, mul_inv_rev, inv_inv]
  obtain ⟨C, j, far⟩ := far _ (interior_subset (inside (Set.mul_mem_mul inv (mul _ (small (sub i')).2 _ (small (sub i)).1))))
  refine ⟨_, ⟨((u' * g)⁻¹, C), ⟨Set.inv_mem_inv.2 (Set.mul_mem_mul (sub i') m), j⟩, rfl⟩, far.trans_eq ?_⟩
  change exc (z.j ((𝓢.cm y).x (𝓢.ρ.toAction _ C))) (z.x C) = exc _ (z.x (𝓢.ρ.toAction g (𝓢.ρ.toAction u' (𝓢.ρ.toAction _ C))))
  simp only [← Action.mul_apply, inv_mul_cancel, Action.one_apply, mul_inv_rev, mul_assoc, mul_one]

end SteinbergRankThree.Gauss.Count
