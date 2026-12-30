import Gln.GaussianModel.SteinbergForms.HodgeMetric.GaussUnits.Lelong

noncomputable section

namespace SteinbergForms.Atom

open GaussianFoundations Maass RankTwoForms ValuedField Filter Topology Filling Lin.Sub FilledFibreForms
open SteinbergRankThree (Bop)
open SteinbergRankThree.Bop (Deep)
open SteinbergRankThree.Datum (ℓ)
open Tame (wt)
open scoped MatrixGroups NNReal

variable [SteinbergRankThree.Datum] {n : ℕ} [n.AtLeastTwo] {K : Lin} [Tensor K] [ValuedField K] {G I O : Type} [Group G] [TopologicalSpace G] {𝒰 : Ultrafilter I}
  {Γ : Subgroup (G × SL(n, ℚ_[ℓ]))} {V : ValuedPow 𝒰 1 K} {out : I → O} {b : O → Leaf.Roots SteinbergRankThree.Half.Cl} {Y : Filled Γ V out b} {θ w : ℝ}
  {v : ℝ → Y.Pt → ℝ} {d : Y.Pt → ℝ} {F : Finset (G × SL(n, ℚ_[ℓ]))} {p : G × SL(n, ℚ_[ℓ]) → ℝ≥0} {N : Set (G × SL(n, ℚ_[ℓ]))}

theorem integral_mem : (integral n G : Set _) ∈ 𝓝 (1 : G × SL(n, ℚ_[ℓ])) := eventually_all.2 fun i => eventually_all.2 fun j => by
  simpa using (show Continuous fun g : G × SL(n, ℚ_[ℓ]) => g.2.1 i j by fun_prop).continuousAt.eventually_mem (x := 1)
    ((IsUltrametricDist.isOpen_closedBall 0 one_ne_zero).mem_nhds (mem_closedBall_zero_iff.2 ((integral n G).one_mem i j)))

theorem Meets.anti {U a c c' y x} (h : Meets Y U a c y x) (l : c' ≤ c := by linarith) : Meets Y U a c' y x :=
  Eventually.mono h fun _ => .imp_right (Cells.antitone_shell _ _ l ·)

theorem nonneg_of_mem_lengthDefects_for_cost (h : v ∈ integralFormColengthConeCost Y.toFibre) (o : 0 ≤ θ) (x) : 0 ≤ v θ x := by
  refine Submodule.span_induction (p := fun v _ => 0 ≤ v θ x) ?_ le_rfl (fun _ _ _ _ => add_nonneg) (fun c _ _ => mul_nonneg c.2) h
  rintro _ ⟨a, -, rfl⟩
  exact sub_nonneg.2 ((len_inf_ball_le ..).trans (by grw [rk_le_one]; simp [abs_of_nonneg o]))

theorem mem_lengthDefects_of_integral_for_cost {a} (h : Y.gauss.Integral (wt n w) a) : (fun θ x => cost θ (a x)) ∈ integralFormColengthConeCost Y.toFibre :=
  Submodule.subset_span ⟨a, ⟨⟨_, h.1⟩, (ae_deep h).mono fun _ => Bop.deep_zero_iff.1⟩, rfl⟩

theorem cost_mean_lengthDefect_eq_sub_length (a : Y.Pt → Bop V.K) : (Y.gauss.mean fun x => cost θ (a x)) = θ - Y.gauss.length 0 θ a := by simp [cost, Frames.List.length]

variable (F p) in
def sample (u : Y.Pt → ℝ) (x : Y.Pt) : ℝ := ∑ g ∈ F, p g * u (Y.toric.move g x)

theorem mean_sample (one : ∑ g ∈ F, p g = 1) (h : ∀ g ∈ F, (Y.gauss.mean fun x => d (Y.toric.move g x)) = Y.gauss.mean d) :
    Y.gauss.mean (sample F p d) = Y.gauss.mean d := by
  unfold sample; simp +contextual only [Weight.map_sum, Weight.const_mul, h]; rw [← Finset.sum_mul, ← NNReal.coe_sum, one]; simp

theorem sample_defects (one : ∑ g ∈ F, p g = 1) (h : d ∈ defects Y.toFibre) : sample F p d ∈ defects Y.toFibre ∧ Y.gauss.mean (sample F p d) = Y.gauss.mean d := by
  have this (g) : (fun x => d (Y.toric.move g x)) ∈ defects Y.toFibre ∧ (Y.gauss.mean fun x => d (Y.toric.move g x)) = Y.gauss.mean fun x => d x := by
    refine Submodule.span_induction ?_ ⟨zero_mem _, rfl⟩ (fun _ _ _ _ h k => ⟨add_mem h.1 k.1, by simp [h.2, k.2]⟩)
      (fun c _ _ h => ⟨Submodule.smul_mem _ c h.1, by simp [NNReal.smul_def, h.2]⟩) h
    rintro _ ⟨a, ⟨_, m⟩, rfl⟩
    exact ⟨Submodule.subset_span ⟨_, ⟨_, Y.toric.move_mem g m⟩, rfl⟩, by simpa [Frames.List.rank] using Y.toric.rank_move m g⟩
  exact ⟨by simpa only [Finset.sum_fn] using! sum_mem fun g (_ : g ∈ F) => Submodule.smul_mem _ (p g) (this g).1, mean_sample one fun g _ => (this g).2⟩

variable (lv : Level Y)
include lv

theorem Level.cost_sample_mem_lengthDefects_and_mean_eq (int : ∀ g ∈ F, g ∈ integral n G) (one : ∑ g ∈ F, p g = 1) (h : v ∈ integralFormColengthConeCost Y.toFibre) :
    (fun θ => sample F p (v θ)) ∈ integralFormColengthConeCost Y.toFibre ∧ ∀ θ, Y.gauss.mean (sample F p (v θ)) = Y.gauss.mean (v θ) := by
  have this (g) (i : g ∈ F) : (fun θ x => v θ (Y.toric.move g x)) ∈ integralFormColengthConeCost Y.toFibre ∧ ∀ θ, (Y.gauss.mean fun x => v θ (Y.toric.move g x)) = Y.gauss.mean fun x => v θ x := by
    refine Submodule.span_induction ?_ ⟨zero_mem _, fun _ => rfl⟩ (fun _ _ _ _ h k => ⟨add_mem h.1 k.1, by simp [h.2, k.2]⟩)
      (fun c _ _ h => ⟨Submodule.smul_mem _ c h.1, by simp [NNReal.smul_def, h.2]⟩) h
    rintro _ ⟨a, ⟨⟨D, m⟩, l⟩, rfl⟩
    have e (s t) := lv.length s t (int g i) ⟨D, m⟩
    have k := Y.toric.move_mem g m
    refine ⟨Submodule.subset_span ⟨_, ⟨⟨_, k⟩, ?_⟩, rfl⟩, fun θ => by simp only [cost_mean_lengthDefect_eq_sub_length]; exact congrArg _ (e 0 θ)⟩
    simpa [Bop.norm_le_one_iff] using ((Y.gauss.vanishes_iff_length (t := Y.gauss.height (D.mapDomain (g.2 • ·))) k).2 fun s => by
      rw [e, sub_self]; exact Y.gauss.length_eq_zero (l.mono fun _ => Bop.norm_le_one_iff.1) s).ae
  exact ⟨by simpa only [Finset.sum_fn] using! sum_mem fun g i => Submodule.smul_mem _ (p g) (this g i).1, fun θ => mean_sample one fun g i => (this g i).2 θ⟩

variable (cir : Circles Y) (tub : Tubular Y)
include cir tub

theorem exists_tile (mem : N ∈ 𝓝 1) (int : N ⊆ integral n G) : ∃ U ∈ 𝓝 1, ∃ a C, ∀ {P : _ → Prop}, (∀ᶠ p in (𝓝 1).smallSets ×ˢ atTop, P p) → ∃ p, P p ∧
    ∃ s : Finset _, ↑s ⊆ N ∧ ∀ᶠ y in centres Y, ∀ v ∈ integralFormColengthConeCost Y.toFibre, ∀ d ∈ defects Y.toFibre, ∀ {z w κ α}, Y.gauss.Integral (wt n w) z → 0 < κ →
      (∀ u ∈ s, ∀ᶠ q in deep Y p (Y.toric.move u y), (z q.2).len (κ * q.1) ≤ κ * q.1 * (α + d q.2) + v (κ * q.1) q.2) →
        ∀ᶠ x in Y.large, Meets Y U a (κ⁻¹ / 2 + C) y x → Flat x ∧ (z x).len 4⁻¹ ≤ (α + d x) / 4 + v 4⁻¹ x := by
  obtain ⟨U, u, tub⟩ := tub N mem
  obtain ⟨a, tub, ⟨C, cir⟩, ord⟩ := (tub.and (cir.and lv.ord)).exists
  refine ⟨U, u, a, C, fun h => ?_⟩
  obtain ⟨U', u', h⟩ := eventually_smallSets.1 h.curry
  obtain ⟨a', h, ord'⟩ := ((h U' le_rfl).and lv.ord).exists
  obtain ⟨s, sub, C', tub⟩ := tub U' u' a' {1}
  refine ⟨_, h, s, sub, eventually_centres.2 fun g i => eventually_map.2 ?_⟩
  filter_upwards [eventually_map.1 (cir g i), eventually_map.1 (tub g i), eventually_map.1 (ord g i),
    s.eventually_all.2 fun u m => eventually_map.1 (ord' _ ((integral n G).mul_mem i (int (sub m))))] with y cir tub ord ord' v hv d hd z w κ α hz k H
  simp only [Y.toric.move_mul] at ord'; generalize Y.toric.move g y = y at *
  simp only [deep, eventually_inf_principal, eventually_curry_iff, ← Finset.eventually_all] at H
  obtain ⟨c, H, c₁, c₂⟩ := ((tendsto_natCast_atTop_atTop.atTop_div_const two_pos).eventually (H.and ((eventually_ge_atTop C').and (eventually_ge_atTop κ⁻¹)))).exists
  have := inv_pos.2 k
  filter_upwards [ord.2, deep_of_flat hz.vanishes, cir U _ (add_mem hv (mem_lengthDefects_of_integral_for_cost hz)) d hd (α := 1 - α) (θ := 4⁻¹) (Θ := κ * (c / 2)) (s := κ⁻¹ / 2) (c := c)
    (by simp) ⟨by positivity, by linarith⟩ (by apply le_of_eq; field_simp; ring) <| by
      filter_upwards [H, tub (c / 2) (by positivity), s.eventually_all.2 fun u m => (ord' u m).2, deep_of_flat hz.vanishes] with x H tub ord deep meets
      obtain ⟨u, m, meets⟩ := tub meets.anti
      replace meets : Meets Y U' a' (c / 2) (Y.toric.move u y) x := by simpa [Y.toric.move_one] using meets
      have flat := ord u m _ _ meets
      simp only [Pi.add_apply, cost, lenIn_deep (deep (flat · 0))]; linarith [H u m ⟨meets, flat⟩]] with x ord deep H meets
  have flat : Flat x := (ord _ _ meets · 0)
  simp only [Pi.add_apply, cost, lenIn_deep (deep flat)] at H
  exact ⟨flat, by linarith [H meets]⟩

set_option maxHeartbeats 600000 in
open Classical in
theorem share_le (ber : Bernstein Y) : ∃ N ∈ 𝓝 (1 : G × SL(n, ℚ_[ℓ])), N ⊆ integral n G ∧ ∀ N₀ ∈ 𝓝 (1 : G × SL(n, ℚ_[ℓ])), ∃ C > 0,
    ∀ N₁ ∈ 𝓝 (1 : G × SL(n, ℚ_[ℓ])), ∀ (F : Finset (G × SL(n, ℚ_[ℓ]))) (p : _ → ℝ≥0), ↑F ⊆ N → ∑ g ∈ F, p g = 1 →
    ∀ᶠ κ in 𝓝[>] 0, ∀ {ε t w Z a} {L : Type} [Finite L] (X : Y.Pt → L → _) (Ω : L → Set _) (bad : _ → Finset L) {σ : _ → ℝ}, ε ∈ Set.Ioc 0 12⁻¹ → Controls Y κ ε t Z →
      Tame.NearUnit Y.toFibre w (ε / 16) a → Off Y.sites a → w ≤ t - ε * κ → Bdd σ → (∀ y l, X y l ≤ Y.frame (wt n t)) →
      (∀ l, ∀ g ∈ Ω l, ∀ u ∈ N₁, ∀ᶠ y in Y.gauss.mean.ae, X y l ≤ Z (Y.toric.move (g * u) y)) →
      (∀ y, ∑ l ∈ bad y, len ((Y.act _ (wt n t) a).act (lat (Y.frame (wt n (ε * κ))))) (ball 2⁻¹ ⊔ sub (X y l)) < ε * rk (Y.frame (wt n (ε * κ)))) →
      (∀ y, ∀ u ∈ N₀, σ y ≤ ∑ g ∈ F, if ∃ l ∈ bad y, u * g ∈ Ω l then (p g : ℝ) else 0) → Y.gauss.mean σ ≤ C * ε := by
  obtain ⟨N, mem, ber⟩ := ber
  refine ⟨_, inter_mem mem integral_mem, Set.inter_subset_right, fun N₀ m₀ => ?_⟩
  obtain ⟨U, hU, cover⟩ := tub _ (inter_mem m₀ integral_mem)
  obtain ⟨a₀, cover, C₀, outer⟩ := (cover.and cir).exists
  obtain ⟨B, B0, ber⟩ := ber U hU a₀ (1 + C₀)
  refine ⟨80 * B, by positivity, fun N₁ m₁ F p hF one => ?_⟩
  obtain ⟨U₁, hU₁, a₁, C₁, tile⟩ := exists_tile lv cir tub (inter_mem m₁ integral_mem) Set.inter_subset_right
  obtain ⟨s₀, hs₀, C, cover⟩ := cover U₁ hU₁ a₁ F
  filter_upwards [self_mem_nhdsWithin, (tendsto_inv_nhdsGT_zero.atTop_div_const two_pos).eventually
    ((eventually_ge_atTop (C₁ + C)).and ((eventually_ge_atTop (-C₁)).and (eventually_ge_atTop 1)))]
    with κ (k : 0 < κ) ⟨k₁, k₂, k₃⟩ ε t w Z a L _ X Ω bad σ ⟨e, e₁⟩ con unit off wide bd frame le small share
  have pos : 0 < κ / 8 := by positivity
  obtain ⟨q, make, s₁, hs₁, tile⟩ := tile (con.exists_form k e)
  obtain ⟨v, hv, mv, S, hS, make⟩ := make _ pos
  obtain ⟨_, a', int, tight, long⟩ := exists_saturated (t := 8⁻¹) unit.1 (by simp) pos.le (show 0 < κ / 8 * (ε / 2) by positivity)
  obtain ⟨hV, mV⟩ := lv.cost_sample_mem_lengthDefects_and_mean_eq (fun _ m => (hF m).2) one (add_mem hv (mem_lengthDefects_of_integral_for_cost int))
  obtain ⟨m, bm, -, mm, ber⟩ := ber _ hV _ pos _ (mul_pos pos e)
  replace mm : Y.gauss.mean m ≤ 3 * (κ / 8 * ε) := by
    have := unit.2.trans (Y.gauss.length_le_add 0 1 0 8⁻¹ a)
    rw [mV] at mm; simp only [Pi.add_def, Weight.map_add, cost_mean_lengthDefect_eq_sub_length] at mm; norm_num [abs_of_pos] at this long; nlinarith
  suffices ∀ᶠ y in Y.gauss.mean.ae, κ / 32 * σ y ≤ B * (m y + 17 * (κ / 8 * ε)) by
    have := Y.gauss.mean.mono_ae this
    grw [Weight.const_mul, Weight.const_mul, Weight.map_add, Weight.const, Weight.IsMean.mass_eq, mm] at this
    exact le_of_mul_le_mul_left (by linarith) k
  replace cover := cover 1 (integral n G).one_mem; replace outer := outer 1 (integral n G).one_mem
  rw [Y.toric.move_one, Filter.map_id] at cover outer
  have mul (u : s₀) (g : F) := (integral n G).mul_mem (hs₀ u.2).2 (hF g.2).2
  filter_upwards [ber, cover, outer, eventually_all.2 fun i : s₀ × F => eventually_map.1 (eventually_centres.1 tile _ (mul i.1 i.2)),
    eventually_all.2 fun i : (s₀ × F) × s₁ => eventually_map.1 (eventually_centres.1 hS _ ((integral n G).mul_mem (mul i.1.1 i.1.2) (hs₁ i.2.2).2)),
    eventually_all.2 fun l => eventually_all.2 fun i : (s₀ × F) × s₁ => eventually_imp_distrib_left.2 fun h => le l (i.1.1 * i.1.2) h _ (hs₁ i.2.2).1]
    with y ber cover outer tile good le
  obtain ⟨f, hf, lf, d, hd, md, H⟩ := make (X := fun l : bad y => X y l) (Set.finite_range fun i : (s₀ × F) × s₁ => Y.toric.move (i.1.1 * i.1.2 * i.2) y)
    (Set.range_subset_iff.2 good) (frame y ·) (map_sub (wt n) .. ▸ widen unit.1 wide) off (mul_pos e k) ((Finset.sum_coe_sort ..).trans_lt (small y))
  have all := add_mem (add_mem hv (mem_lengthDefects_of_integral_for_cost int)) (mem_lengthDefects_of_integral_for_cost hf)
  have low (l : bad y) (i : s₀ × F) (h : i.1.1 * i.2.1 ∈ Ω l) : ∀ᶠ x in Y.large, Meets Y U₁ a₁ (κ⁻¹ / 2 + C₁) (Y.toric.move (i.1 * i.2) y) x →
      16⁻¹ ≤ v 4⁻¹ x + cost 4⁻¹ (a' x) + cost 4⁻¹ (f x) + 4⁻¹ * d x := by
    obtain ⟨z, hz, rel, H⟩ := H l
    filter_upwards [tile i v hv d hd hz k fun u m => H _ ⟨(i, ⟨u, m⟩), Y.toric.move_mul ..⟩ (Y.toric.move_mul _ u y ▸ le l (i, ⟨u, m⟩) h), tight, deep_of_flat rel,
      deep_of_flat hf.vanishes, deep_of_flat int.vanishes, deep_of_flat unit.1.vanishes] with x H tight rel hf int ha meets
    obtain ⟨flat, H⟩ := H meets
    have x₁ := (ha flat).len_le_mul 4⁻¹ (f x); have x₂ := Bop.len_le_add 4⁻¹ (a x * f x) (-z x)
    have x₃ : (a' x).len 4⁻¹ ≤ (a x).len 4⁻¹ + 8⁻¹ := len_le_of_twist (tight flat) (by simp) _ (a x).lattice_within
    rw [(hf flat).colen (by simp)] at x₁; rw [Bop.len_neg, sub_neg_eq_add, show (a x * f x + z x).len 4⁻¹ = 0 from (rel flat).len] at x₂
    simp only [cost, lenIn_deep (hf flat), lenIn_deep (int flat)]; linarith
  obtain ⟨hD, mD⟩ := sample_defects one hd
  have ceil := Nat.ceil_lt_add_one (inv_pos.2 k).le
  have := outer U _ (lv.cost_sample_mem_lengthDefects_and_mean_eq (fun _ m => (hF m).2) one all).1 _ hD (α := σ y / 4) (Θ := 4⁻¹) (s := 1) (c := ⌈κ⁻¹⌉₊) pos
    ⟨one_pos, by linarith [Nat.le_ceil κ⁻¹]⟩ (by nlinarith [mul_inv_cancel₀ k.ne']) <| by
      filter_upwards [cover (κ⁻¹ / 2 + C₁) (by linarith), eventually_all.2 fun l => eventually_all.2 fun i => eventually_imp_distrib_left.2 fun h =>
        (Y.toric.tendsto_move i.2).eventually (low l i h)] with x cover low meets
      obtain ⟨u, i, meets⟩ := cover (meets.anti (by linarith [Nat.le_ceil κ⁻¹]))
      grw [mul_sub, sub_le_iff_le_add, share y u (hs₀ i).1]
      simp only [sample, Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun g j => ?_
      have := nonneg_of_mem_lengthDefects_for_cost all (θ := 4⁻¹) (by simp) (Y.toric.move g x); have : 0 ≤ d (Y.toric.move g x) := (bdd_and_nonneg_of_mem_defects hd).2 _
      split_ifs with h; swap; · rw [zero_div, mul_zero]; positivity
      obtain ⟨l, m, h⟩ := h
      simp only [Pi.add_apply]; linarith [mul_le_mul_of_nonneg_left (low ⟨l, m⟩ (⟨u, i⟩, ⟨g, j⟩) h (meets g j)) (p g).coe_nonneg]
  refine (ber _ (mul_pos e k) f (Fibre.integral_iff.1 (wt_eq (n := n) ▸ hf)) F p (hF.trans Set.inter_subset_left) one _
    (Submodule.smul_mem _ (κ / 8).toNNReal hD) (κ / 32 * σ y) (this.mono fun x h meets => ?_)).trans ?_ <;>
    try simp only [Pi.smul_apply, NNReal.smul_def, Real.coe_toNNReal _ pos.le, smul_eq_mul]
  · replace h := h meets
    simp only [sample, Pi.add_apply, mul_add, Finset.sum_add_distrib] at h ⊢; linarith
  have mf := (lv.cost_sample_mem_lengthDefects_and_mean_eq (fun _ m => (hF m).2) one (mem_lengthDefects_of_integral_for_cost hf)).2 (κ / 8)
  unfold sample at mf
  rw [Weight.map_add, mf, Weight.const_mul, mD, cost_mean_lengthDefect_eq_sub_length]
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_left md pos.le]) B0.le

end SteinbergForms.Atom
