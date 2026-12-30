import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.Periodic
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.BigCell
import Gln.GaussianModel.SteinbergRankThree.GaussPoints.PeriodicPointCount.PeriodicPoints.FundamentalDomain

noncomputable section
namespace SteinbergRankThree.Gauss.Count
open GaussianFoundations.Motives GaussianFoundations.Ideles Maass Filter Topology Finset
variable [Datum]

namespace Points
open MeasureTheory
open scoped MatrixGroups Pointwise
variable {I : Set SL(3, ℚ_[ℓ])} {O : Set G}

theorem domain_pos : 0 < volume.real Γ.domain :=
  ENNReal.toReal_pos (Γ.isFundamentalDomain.measure_ne_zero (NeZero.ne _)) (measure_ne_top_of_subset subset_closure Γ.exists_domain.choose_spec.2.1.measure_ne_top)

theorem exists_start (o : IsOpen O) (n : O.Nonempty) : ∃ T, IsCompact T ∧ 0 < volume.real T ∧ ∃ U ∈ 𝓝 (1 : G), ∀ g ∈ T, ∀ u ∈ U, (g * u)⁻¹ ∈ O := by
  obtain ⟨g, m⟩ := n.inv
  obtain ⟨T, n, sub, c⟩ := local_compact_nhds (o.inv.mem_nhds m)
  obtain ⟨U, k, sub⟩ := compact_open_separated_mul_right c o.inv sub
  exact ⟨T, c, ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds _ n).ne' c.measure_ne_top, U, k, Set.mul_subset_iff.1 sub⟩

theorem exists_pos_weighs_indicator (i : IsInertCompactOpen I) (v : 0 < volume.real I) (o : IsOpen O) (n : O.Nonempty) {p : ℕ} [P : Fact p.Prime] {ι : Qbar →+* PadicAlgCl p} {s : Split ℚ_[p]}
    (e : ∀ a, ι (embE a) = algebraMap ℚ_[p] _ (s.val (algebraMap E Scal a))) {S : Set G} {γ} (m : S ∈ 𝓝 γ) (levi : Commute (s.mat γ.1.1) (Matrix.single 0 0 1)) :
    ∃ A > 0, Weighs ι s I O (S.indicator 1) A := by
  obtain ⟨T, t, vol, U, nU, mem⟩ := exists_start o n
  have near := (Continuous.tendsto' (f := fun x : G × G × G => (x.2.1⁻¹ * x.1 * x.2.2)⁻¹) (by fun_prop) (γ⁻¹, 1, 1) γ (by simp)) m
  obtain ⟨X, nX, Y, nY, near⟩ := mem_nhds_prod_iff.1 near
  obtain ⟨Z, nZ, sub⟩ := mem_prod_self_iff.1 (nhds_prod_eq (X := G) (Y := G) ▸ nY)
  obtain ⟨J, small, oJ, one⟩ := mem_nhds_iff.1 (inter_mem (isOpen_integers.mem_nhds (one_mem _)) (s.continuous_sl.tendsto' 1 1 (map_one _) (inter_mem nU nZ)))
  obtain ⟨X', inside, oX, w⟩ := mem_nhds_iff.1 (inter_mem nX (((isOpen_cell oJ).preimage s.continuous_slAt).mem_nhds (x := γ⁻¹) (by
    have : Commute (s.slAt γ⁻¹).1 (Matrix.single 0 0 1) := Commute.units_inv_left (u := s.glAt γ) levi
    rw [Special.commute_single_iff] at this
    rw [Set.mem_preimage]
    generalize s.slAt γ⁻¹ = w at this
    exact ⟨fun z => zero_ne_one (.trans (by rw [Matrix.det_fin_three]; simp [this, z]) w.2), by simpa [this, Prod.mk_zero_zero]⟩)))
  obtain ⟨Θ, val, c, supp, range⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen isCompact_singleton oX (Set.singleton_subset_iff.2 w)
  have b : Bump Θ := ⟨Θ.2, c, fun x => (range x).1⟩
  obtain ⟨j, within⟩ : ∃ j, Within s Θ j := by
    have c := c.image s.continuous_slAt
    obtain ⟨B, le⟩ := ((c.inv.mul isCompact_integers).mul c).exists_bound_of_continuousOn (continuous_pi (continuous_entry 0)).continuousOn
    exact (pow_unbounded_of_one_lt B (Nat.one_lt_cast.2 P.out.one_lt)).imp fun j l w a w' b k m i => (norm_le_pi_norm _ i).trans
      ((le _ (Set.mul_mem_mul (Set.mul_mem_mul (Set.inv_mem_inv.2 ⟨w, a, rfl⟩) m) ⟨w', b, rfl⟩)).trans l.le)
  obtain ⟨A, pos, lt⟩ := exists_pos_mul_lt (mul_pos (b.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := volume) c b.nonneg
    ((val rfl).trans_ne one_ne_zero)) (div_pos v domain_pos)) (p ^ (2 * j) * volume.real (T * s.sl '' integers p) / volume.real T)
  refine ⟨A, pos, weighs e i b within oJ (fun _ m => (small m).1) (fun _ m => (inside (supp m)).2) (fun w c x d y => ?_) t
    (t.mul (isCompact_integers.image s.continuous_sl)) (fun _ a k b => Set.mul_mem_mul a ⟨k, b, rfl⟩) vol (fun g a _ b => mem g a _ (small b).2.1) ((mul_comm ..).trans_lt lt)⟩
  exact Set.le_indicator_apply (fun _ => (range w).2) fun no => (image_eq_zero_of_notMem_tsupport fun m =>
    no (near (a := (w, s.sl c, s.sl d)) ⟨(inside (supp m)).1, sub ⟨(small x).2.2, (small y).2.2⟩⟩)).le

theorem sharp (i : IsInertCompactOpen I) (o : IsOpen O) (n : O.Nonempty) {f : G → ℝ} (b : Bump f) {B} (lt : B < ∫ g, f g) : ∀ᶠ p : ℕ in atTop,
    ∀ [Fact p.Prime] {ι : Qbar →+* PadicAlgCl p} {s : Split ℚ_[p]}, s.Integral → (∀ a, ι (embE a) = algebraMap ℚ_[p] _ (s.val (algebraMap E Scal a))) →
      Weighs ι s I O f (B * (volume.real I / volume.real Γ.domain)) := by
  obtain z | v := (measureReal_nonneg (μ := volume) (s := I)).eq_or_lt'
  · exact .of_forall fun _ _ _ _ _ _ => .of_forall fun _ => ⟨∅, Classical.ofNonempty, 1, 1, by simp [z]⟩
  obtain ⟨T, t, vol, U, nU, mem⟩ := exists_start o n
  obtain ⟨A, more, lt⟩ := exists_between lt
  filter_upwards [eventually_sl_mem nU, exists_weight (f := fun g => f g⁻¹) ⟨b.continuous.comp continuous_inv, b.compact.comp_homeomorph (.inv G), fun _ => b.nonneg _⟩
    (lt.trans_eq (integral_inv_eq_self ..).symm)] with p small weight _ ι s int e
  obtain ⟨Θ, b, le, supp, k⟩ := weight int
  have c := t.mul (isCompact_integers.image s.continuous_sl)
  replace vol := vol.trans_le (measureReal_mono (Set.subset_mul_left (t := s.sl '' integers p) T ⟨1, one_mem _, map_one s.sl⟩) c.measure_ne_top)
  have stable : ∀ g ∈ T * s.sl '' integers p, ∀ k ∈ integers p, g * s.sl k ∈ T * s.sl '' integers p := by
    rintro _ ⟨g, a, _, ⟨l, b, rfl⟩, rfl⟩ k m
    exact ⟨g, a, _, ⟨_, mul_mem b m, rfl⟩, by simp [mul_assoc]⟩
  refine weighs e i b (j := 0) (fun w a w' b k m i => ?_) isOpen_integers subset_rfl (fun w m => ?_) (fun w c x d y => ?_) c c stable vol (fun g a k m => ?_) ?_
  · exact pow_zero (p : ℝ) ▸ mem_integers.1 (mul_mem (mul_mem (inv_mem (supp w a).1) m) (supp w' b).1) 0 i
  · have l (i j) : ‖(s.slAt w).1 i j / (s.slAt w).1 0 0‖ ≤ 1 :=
      (norm_div ..).trans_le (div_le_one_of_le₀ ((mem_integers.1 (supp w m).1 i j).trans (supp w m).2) (norm_nonneg _))
    exact ⟨norm_pos_iff.1 (one_pos.trans_le (supp w m).2), lower_mem (l ..) (l ..), upper_mem (by simpa using l 0 1) (by simpa using l 0 2)⟩
  · simpa only [inv_inv, map_inv] using k w _ (inv_mem x) d y
  · obtain ⟨g, a, _, ⟨l, b, rfl⟩, e⟩ := stable g a k m
    exact e ▸ mem g a _ (small int l b)
  · simpa [vol.ne'] using mul_lt_mul_of_pos_right (more.trans_le le) (div_pos v domain_pos)

theorem area_eq {Ψ : Profile 𝔾} (h : tsupport Ψ ⊆ Set.range G.toGt) : Ψ.area = scale * ∫ g, Ψ (G.toGt g) ^ 2 := by
  have m := G.isOpenEmbedding_toGt.measurableEmbedding
  have := m.integral_map (μ := volume.comap G.toGt) (Ψ · ^ 2)
  rwa [m.map_comap, comap_toGt, integral_smul_nnreal_measure,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x n => by simpa using image_eq_zero_of_notMem_tsupport (mt (@h x) n)] at this

end Points
open Points

theorem many {p : ℕ} [Fact p.Prime] {ι : Qbar →+* PadicAlgCl p} {s : Split ℚ_[p]} {v : Place E} (a : s.IsAt v)
    (e : ∀ a, ι (embE a) = algebraMap ℚ_[p] _ (s.val (algebraMap E Scal a))) {O : Set G} (o : IsOpen O)
    (m : ∃ γ ∈ O, Commute (s.mat γ.1.1) (Matrix.single 0 0 1)) :
    ∃ V ∈ 𝓝 1, ∃ c > 0, ∀ᶠ n : ℕ in atTop, ∃ t, Sparse V t ∧ c * (p : ℝ) ^ (6 * n) ≤ #t ∧ ∀ y ∈ t, ∃ γ ∈ O, Periodic ι s n γ y := by
  classical
  clear a v
  obtain ⟨α, _, χ, U, I, tile, base, lt, V, n, apart⟩ := exists_tiles univ_mem
  obtain ⟨a, -, pos⟩ := exists_ne_zero_of_sum_ne_zero (lt.trans_le' (by positivity) : (0 : ℝ) < _).ne'
  obtain ⟨γ, m, levi⟩ := m
  obtain ⟨A, pos, w⟩ := exists_pos_weighs_indicator (base a).2.2 (MeasureTheory.measureReal_nonneg.lt_of_ne' (right_ne_zero_of_mul pos)) (base a).1 (base a).2.1 e (o.mem_nhds m) levi
  refine ⟨V, n, A, pos, w.mono fun _ ⟨t, x, u, γ, inj, m, sum⟩ => ?_⟩
  have one := subset_tsupport _ (tile a).2.1.ne'
  have eq {δ δ' g} (b : δ ∈ t) (c : δ' ∈ t) (v : g ∈ V) (e : g • G.toGt (u δ) • (x δ).point = G.toGt (u δ') • (x δ').point) : δ = δ' :=
    inj b c (apart a a _ (m δ b).1 _ (m δ' c).1 _ (m δ b).2.1 _ (m δ' c).2.1 1 1 one one g v (by simpa using e)).2
  refine ⟨t.image fun δ => G.toGt (u δ) • (x δ).point, forall_mem_image.2 fun δ b g v c => ?_, sum.trans ?_,
    forall_mem_image.2 fun δ b => ⟨γ δ, Set.mem_of_indicator_ne_zero (m δ b).2.2.2.ne', (m δ b).2.2.1⟩⟩
  · obtain ⟨δ', c, e⟩ := mem_image.1 c
    obtain rfl := eq b c v e.symm
    exact e.symm
  · rw [card_image_of_injOn fun δ b δ' c e => eq b c (mem_of_mem_nhds n) (by simpa using e), cast_card]
    exact sum_le_sum fun _ _ => Set.indicator_apply_le' (by simp) (by simp)

theorem tiles {V₀ : Set 𝔾} (h : V₀ ∈ 𝓝 1) : ∃ 𝒯 : Finset (Profile 𝔾), (∀ χ ∈ 𝒯, tsupport χ ⊆ V₀ ∧ 0 < χ 1 ∧ ∀ u, χ u ≤ 1) ∧
    ∃ V ∈ 𝓝 (1 : Gt), ∀ Ψ : Profile 𝔾, tsupport Ψ ⊆ Set.range G.toGt → ∀ᶠ p : ℕ in atTop,
      ∀ [Fact p.Prime] (ι : Qbar →+* PadicAlgCl p) (s : Split ℚ_[p]) (v : Place E), s.IsAt v → s.Integral →
        (∀ a, ι (embE a) = algebraMap ℚ_[p] _ (s.val (algebraMap E Scal a))) → ∀ᶠ n : ℕ in atTop,
          ∃ (t : Finset CMPoint) (χ : CMPoint → Profile 𝔾) (γ : CMPoint → G),
            (∀ y ∈ t, χ y ∈ 𝒯 ∧ Periodic ι s n (γ y) y ∧ 0 < Ψ (G.toGt (γ y))) ∧
            (∀ y ∈ t, ∀ y' ∈ t, ∀ u u' : Gt, u ∈ tsupport (χ y) → u' ∈ tsupport (χ y') → ∀ g ∈ V, g • u • y = u' • y' → y = y') ∧
            3 / 4 * (p : ℝ) ^ (6 * n) * Ψ.area ≤ ∑ y ∈ t, Ψ (G.toGt (γ y)) ^ 2 * (χ y).area := by
  classical
  obtain ⟨α, _, χ, O, I, tile, base, lt, V, nV, apart⟩ := exists_tiles h
  refine ⟨univ.image χ, forall_mem_image.2 fun a _ => tile a, V, nV, fun Ψ sub => ?_⟩
  have b : Bump fun g => Ψ (G.toGt g) ^ 2 := ⟨(Ψ.continuous.comp G.isOpenEmbedding_toGt.continuous).pow 2,
    .intro (G.isOpenEmbedding_toGt.isInducing.isCompact_preimage' Ψ.hasCompactSupport sub) fun _ n => by simpa using image_eq_zero_of_notMem_tsupport n,
    fun _ => sq_nonneg _⟩
  rw [area_eq sub]
  obtain z | v := (MeasureTheory.integral_nonneg (μ := MeasureTheory.volume) (f := fun g => Ψ (G.toGt g) ^ 2) b.nonneg).eq_or_lt'
  · exact .of_forall fun _ _ _ _ _ _ _ _ => .of_forall fun _ => ⟨∅, 0, 1, by simp [z]⟩
  obtain ⟨B, less, more⟩ := (((continuous_const_mul _).tendsto _).eventually_const_lt (mul_lt_mul_of_pos_right lt v)).exists_lt
  filter_upwards [eventually_all.2 fun a => sharp (base a).2.2 (base a).1 (base a).2.1 b less] with p w _ ι s _ _ int e
  filter_upwards [eventually_all.2 fun a => w a int e] with n w
  choose t x u γ inj m sum using w
  have : Nonempty α := (nonempty_of_sum_ne_zero (lt.trans_le' (by positivity) : (0 : ℝ) < _).ne').to_type
  have : Nonempty (Σ _ : α, Γ) := this.map (⟨·, 1⟩)
  let y (k : Σ _ : α, Γ) := G.toGt (u k.1 k.2) • (x k.1 k.2).point
  replace m (k) (h : k ∈ univ.sigma t) := m k.1 k.2 (mem_sigma.1 h).2
  have eq {k l} (a : k ∈ univ.sigma t) (b : l ∈ univ.sigma t) (u u' : Gt) (c : u ∈ tsupport (χ k.1)) (d : u' ∈ tsupport (χ l.1)) (g) (v : g ∈ V)
      (e : g • u • y k = u' • y l) : k = l := by
    have := apart _ _ _ (m k a).1 _ (m l b).1 _ (m k a).2.1 _ (m l b).2.1 u u' c d g v e
    obtain ⟨⟨i, δ⟩, j, δ'⟩ := k, l
    obtain ⟨rfl, e⟩ := this
    exact congrArg _ (inj _ (mem_sigma.1 a).2 (mem_sigma.1 b).2 e)
  have one (a) := subset_tsupport _ (tile a).2.1.ne'
  obtain ⟨r, inv⟩ : ∃ r : CMPoint → _, ∀ k ∈ univ.sigma t, r (y k) = k := ⟨_, fun k m => Set.InjOn.leftInvOn_invFunOn (s := univ.sigma t) (f := y)
    (fun k a l b e => eq a b 1 1 (one _) (one _) 1 (mem_of_mem_nhds nV) (by simpa using e)) m⟩
  refine ⟨(univ.sigma t).image y, fun z => χ (r z).1, fun z => γ (r z).1 (r z).2, forall_mem_image.2 fun k a => ?_,
    forall_mem_image.2 fun k a => forall_mem_image.2 fun l b => ?_, ?_⟩
  · simp only [inv k a]; exact ⟨by simp, (m k a).2.2.1, Divisor.apply_pos.2 (sq_pos_iff.1 (m k a).2.2.2)⟩
  · simp only [inv k a, inv l b]; exact fun u u' c d g v e => congrArg y (eq a b u u' c d g v e)
  rw [sum_image (Set.LeftInvOn.injOn inv), sum_congr (g := fun k => Ψ (G.toGt (γ k.1 k.2)) ^ 2 * (χ k.1).area) rfl fun k a => by simp only [inv k a], sum_sigma]
  simp only [← sum_mul]
  refine le_trans ?_ (sum_le_sum fun a _ => mul_le_mul_of_nonneg_right (sum a) (show 0 ≤ (χ a).area from MeasureTheory.integral_nonneg fun _ => sq_nonneg _))
  have d := domain_pos
  refine le_of_eq_of_le (by field_simp) ((mul_le_mul_of_nonneg_right (a := p ^ (6 * n) / MeasureTheory.volume.real Γ.domain) more.le (by positivity)).trans_eq ?_)
  simp only [sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end SteinbergRankThree.Gauss.Count
