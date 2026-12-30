import Gln.GaussianModel.SteinbergForms.Deformation.Chow.GridSections

noncomputable section
namespace SteinbergForms.Deform
open Filter Topology GaussianFoundations Maass RankTwoForms ValuedField SteinbergRankThree.Half SteinbergRankThree.Lam MeasureTheory Set Function
open SteinbergRankThree (AdicField Bop generic)
open scoped NNReal Pointwise

variable [Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {α : Type} [Fintype α] [DecidableEq α] {B : Bounds} {r : Width}
  (X : Deformation α K 6 B r) (A : Lam.Framing K) {Y : α → K.Sub Unit} (a : α) {ρ : ℝ}

theorem exists_grid {x : Width} (p : x.Pos) (l : 1 < ρ) : ∀ᶠ s : ℝ in 𝓝[>] 0, ∃ (t : Hs₂ → _) (d : Width), IsCover t ∧ 1 ≤ d ∧ x ≤ s • d ∧
    (∀ᶠ z in nearVertex Hs₂, ∀ s ≥ 0, ‖t z‖ ≤ (ℓ : ℝ) ^ s → poles d z ≤ s) ∧ ∀ S ∈ generic Hs₂, ∃ (τ : _) (Z : Finset Hs₂), ‖τ‖ < 1 ∧
      (∀ z ∈ Z, z ∈ region Hs₂ 0 ∧ z ∈ S) ∧ (∀ z ∈ region Hs₂ 0, t z = τ → z ∈ Z) ∧
        Z.card * (s ^ (2 * m) / (2 * m).factorial) ≤ ∏ j, ρ * Lam.chi * (Lam.peakDeg m * (ρ * x j)) ^ m := by
  have L := ell_pos_real
  filter_upwards [self_mem_nhdsWithin, eventually_all.2 fun j => nhdsWithin_le_nhds (((continuous_mul_const (ℓ : ℝ)).tendsto' 0 0 (zero_mul _)).eventually_le_const
    (sub_pos.2 (lt_mul_left (p j) l)))] with s (s0 : 0 < s) small
  let d (j) := ℓ * ⌈x j / (s * ℓ)⌉₊
  have d0 (j) : 0 < d j := by have := p j; have := (Fact.out : ℓ.Prime).pos; positivity
  obtain ⟨t, c, grow, card⟩ := exists_cover (lt_mul_left Lam.Lists.chi_pos l) d0 fun _ => dvd_mul_right ..
  have few {τ} (h : ‖τ‖₊ < 1) (Z : Finset Hs₂) (k : ↑Z ⊆ {z ∈ region Hs₂ 0 | t z = τ}) :=
    card Z (fun z m => ⟨(k m).1, (k m).2 ▸ h⟩) fun _ a _ b => (k a).2.trans (k b).2.symm
  have fin {τ} (h : ‖τ‖₊ < 1) : {z ∈ region Hs₂ 0 | t z = τ}.Finite := by
    by_contra i
    obtain ⟨N, l⟩ := exists_nat_gt ((2 * m).factorial * ∏ j, ρ * Lam.chi * (Lam.peakDeg m * d j : ℝ) ^ m)
    obtain ⟨Z, k, rfl⟩ := Set.Infinite.exists_subset_card_eq i N
    exact l.not_ge (few h Z k)
  refine ⟨t, (d ·), c, fun j => Nat.one_le_cast.2 (d0 j), fun j => ?_, grow.mono fun z h u p l => ?_, fun S g => ?_⟩
  · simp only [d, Pi.smul_apply, smul_eq_mul, Nat.cast_mul]; grw [← Nat.le_ceil]; exact le_of_eq (by field_simp)
  · have n (j) : (0 : ℝ) < pole (z j) := NNReal.coe_pos.2 (one_pos.trans_le (polar.one_le _))
    have := (NNReal.coe_le_coe.2 h).trans (max_le (Real.one_le_rpow Bop.one_lt.le p) l)
    push_cast at this
    rw [← Real.logb_le_iff_le_rpow Bop.one_lt (Finset.prod_pos fun j _ => pow_pos (n j) _), Real.logb_prod _ _ fun j _ => (pow_pos (n j) _).ne'] at this
    simpa only [Real.logb_pow, poles] using this
  obtain ⟨τ, h, k⟩ := c.exists_generic (fin (τ := 0) (by simp)) g
  rw [sub_zero] at h
  refine ⟨τ, (fin h).toFinset, h, fun z m => have m := (fin h).mem_toFinset.1 m; ⟨m.1, k z m.1 m.2⟩, by simp +contextual, ?_⟩
  have := Lam.Lists.chi_pos
  grw [few h _ (by simp)]
  calc _ = ∏ j, ρ * Lam.chi * (Lam.peakDeg m * (s * d j)) ^ m := by simp only [Fin.prod_univ_two, mul_pow]; field_simp; ring
    _ ≤ _ := by
      gcongr ∏ _, _ * (_ * ?_) ^ m with j
      have := p j
      grw [Nat.cast_mul, (Nat.ceil_lt_add_one (by positivity)).le, ← mul_assoc, mul_add_one, mul_div_cancel₀ _ (by positivity), show s * ℓ ≤ _ from small j]; simp

theorem exists_bounded (fix : ∀ g u : G, u.1 ∈ unseen → X.fibre (g * u) = X.fibre g) (off : ∀ b, On A.source.sitesᶜ (Y b)) (p : r.Pos) {W ε b κ : ℝ} (W0 : 0 < W)
    (w : A.w = (Lam.peakDeg m : ℝ) • W • r) (l : 1 < ρ) (e : 0 < ε) (b1 : b ≤ 1)
    (fill : ∀ g h, ∀ᶠ z in generic Hs₂, z ∈ region Hs₂ 0 → ∃ M, b ≤ rk M ∧ κ ≤ (X.fibre g h z).corank (update Y a M)) :
    ∃ S ≤ A.source.space, exc A.source.space S ≤ (1 - b) * ρ ^ (6 * m + 3) * rk A.source.space ∧
      ∃ V ∈ 𝓝 1, ∀ᶠ β in 𝓝[>] 0, Bounded X A Y a (W • r) S V β (κ - 2 * ε - ρ⁻¹ * (B.C / W)) (ρ⁻¹ * X.share a) := by
  have C1 := B.one_le
  have lim (c : ℝ) := ((continuous_const_mul c).tendsto' 0 0 (mul_zero _)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨s, ⟨t, d, cov, d1, le, grow, grid⟩, (s0 : 0 < s), η1, slow⟩ := ((exists_grid (p.smul W0) l).and (eventually_mem_nhdsWithin.and
    (((lim (ρ ^ 2)).eventually_lt_const one_pos).and (eventually_all.2 fun j => (lim (ρ ^ 2)).eventually_le_const (u := ε / B.C * r j) (by have := p j; positivity))))).exists
  obtain ⟨g, hg⟩ := G.toGc_surjective.exists.1 A.label.nonempty
  obtain ⟨O, sub, op, mem⟩ := mem_nhds_iff.1 (inter_mem (A.label.isOpen_window.mem_nhds hg)
    (G.isOpenQuotientMap_toGc.isOpenMap.image_mem_nhds (smul_mem_nhds_self.2 (B.near_mem e))))
  obtain ⟨k, δ, U, hU, vol, V, hV, covers⟩ := exists_atlas op ⟨_, mem⟩
    (measure_ne_top_of_subset (fun _ m => subset_closure (sub m).1) A.label.bounded.measure_ne_top) l
  choose τ Z lt gen all card using fun j => grid _ (fill g (unitMat (δ j)))
  have (j z) (m : z ∈ Z j) : ∃ M, On A.source.sitesᶜ M ∧ b ≤ rk M ∧ κ ≤ (X.fibre g (unitMat (δ j)) z).corank (update Y a M) := by
    obtain ⟨M, h⟩ := (gen j z m).2 (gen j z m).1
    obtain ⟨N, o, x, y⟩ := (X.fibre g (unitMat (δ j)) z).exists_corank_off a A.source.countable off M
    exact ⟨N, o, by rwa [x, y]⟩
  choose! M o rank cor using this
  obtain ⟨S, hS, x, ran⟩ := exists_preimages A.source.space (Finset.univ.sigma Z) (fun j => A.label.app (view (W • r) (unitMat (δ j.1))) A.source.sec j.2)
    fun j m => ⟨isProj_cell A (hU j.1).1.measurableSet (ρ ^ 2 * s), o _ _ (Finset.mem_sigma.1 m).2⟩
  have win (j) : U j ⊆ A.label.window := fun _ m => (sub ((hU j).2 m)).1
  refine ⟨S, hS, x.trans ?_, V, hV, ?_⟩
  · have := A.label.unit_pos; have := Lam.Lists.chi_pos; have := sub_nonneg.2 b1; have := p 0; have := p 1
    simp only [Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul] at card
    grw [Finset.sum_le_sum fun j m => mul_le_mul_of_nonneg_left (sub_le_sub_left (rank _ _ (Finset.mem_sigma.1 m).2) 1) (Bop.rank_nonneg _)]
    calc _ = ∑ j, volume.real (U j) * ((1 - b) * A.label.unit * (ρ ^ 2) ^ (2 * m) * ((Z j).card * (s ^ (2 * m) / (2 * m).factorial))) := by
          rw [Finset.sum_sigma]; refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Finset.sum_const, nsmul_eq_mul, rank_cell _ (hU j).1.measurableSet (win j) (by positivity) η1, mul_pow]; ring
      _ ≤ _ := by
        grw [card, ← Finset.sum_mul, vol, A.rk_space, Lam.Lists.vol_rate, w]
        simp only [Lam.cellUnit, DimGroup.vol, Fin.prod_univ_two, Pi.smul_apply, smul_eq_mul, mul_pow]; exact le_of_eq (by field_simp; ring)
  let Γs : Grids X A Y a (W • r) S V t (ρ ^ 2 * s) κ ε := ⟨k, δ, U, g, fun j => (hU j).1, win, fun j x m => by
    obtain ⟨_, ⟨u, n, rfl⟩, e⟩ := (sub ((hU j).2 m)).2
    exact ⟨u, n, by simpa only [mul_inv_cancel_left] using fix (g * u) ((g * u)⁻¹ * x) (G.toGc_eq_one.1 (by simp [← e]))⟩, mem_of_mem_nhds hV, covers,
    fun j => ⟨τ j, lt j, fun y a b => have m := all j y a b; ⟨_, o j y m, cor j y m, fun c l => ran c l ⟨j, y⟩ (by simpa)⟩⟩⟩
  filter_upwards [Ioo_mem_nhdsGT one_half_pos, (lim (3 * ρ + 1)).eventually_le_const (u := ρ * s * (ρ - 1)) (by have := sub_pos.2 l; positivity)] with β h small
  have β0 := h.1
  have := Γs.bounded (η' := ρ * (s + 3 * β)) off cov grow d1 le p W0 s0 w h e (by positivity) η1.le (by linarith) fun j => by linarith [slow j]
  rwa [div_mul_cancel_right₀ (by positivity)] at this

end SteinbergForms.Deform
