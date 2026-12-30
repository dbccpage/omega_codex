import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Frame.BranchProjections
import Gln.Reciprocity.FontaineMazur.MonodromyGroup.Family.Lattice

noncomputable section

open Filter Topology Real Set MeasureTheory MetricLattice

namespace FontaineMazurTheory.Monodromy

namespace Frame

open CatZeroCone EuclideanCone CompleteMetricLattice
open scoped RealInnerProductSpace NNReal

variable {Λ : DepthSpace} {G : Ground Λ} {P : PrimeDepths Λ} {𝓠 : Filter ℕ} {F T : ℝ → G.Sub} {W W' : G.Sub} {s s' e : ℕ} {ε : ℝ}

theorem eventually_val_inf_le [k : IsThick 𝓠] (h : Algebraic P ⊤ 𝓠 T) (W : G.Sub) (c : ℝ) (pos : 0 < ε) :
    ∀ᶠ x in atTop, val (W ⊓ T x) ≤ val (W ⊓ T c) + 4 * ε := by
  obtain ⟨Q, mem, θ, hθ, inv⟩ := h ε pos
  rw [eventually_top] at inv
  obtain ⟨r, hr, share⟩ := k.exists_share Q mem
  obtain ⟨C, -, hC⟩ := exists_contact_le W (T c) pos
  have ht : 0 < θ * exp c := by positivity
  filter_upwards [(IsRange.tendsto_add atTop (-c)).eventually ((Lemma1.exists_prime share hr hθ θ⁻¹).and
    (eventually_ge_atTop (C / (ε * (θ * exp c)))))] with x ⟨⟨p, hQ, hp, large, l₁, l₂⟩, big⟩
  have good : relVal W (T c) - relAt P p (θ * exp c) W (T c) ≤ 2 * ε := by
    have := hC _ (depth_nonneg P p ht.le)
    rw [Lemma1.contact_eq hp, size_depth hp] at this
    exact le_of_mul_le_mul_left (by linarith [(div_le_iff₀ (mul_pos pos ht)).1 (big.trans l₁)]) (mul_pos ht (log_prime_pos hp))
  have a₁ := relAt_le_distAt'.trans ((inv c).distAt_le p hQ large)
  have a₂ := (relAt_le_distAt (P := P) (p := p) (t := θ * exp c)).trans (distAt_le_dist.trans ((inv x).dist_le (c + log p) ⟨by linarith, by linarith⟩))
  have a₃ := (relAt_triangle W (T x) (T c)).trans (add_le_add relAt_le_relVal ((relAt_triangle _ _ _).trans (add_le_add a₂ a₁)))
  simp only [relVal] at good a₃
  linarith

theorem mem_fresh (hW : W ∈ span F univ (Iio e)) : W ∈ span F univ {e}ᶜ := span_mono subset_rfl (fun _ h => ne_of_lt h) hW

namespace IsRandom

variable (h : IsRandom P 𝓠 F)
include h

theorem algebraic_pair (b : Bool) (s s' e : ℕ) : Algebraic P ⊤ 𝓠 fun c => pair b s s' (F c) e := by
  have := h.thick
  cases b
  exacts [(h.algebraic.map _).inf (h.algebraic.map _), (h.algebraic.map _).sup (h.algebraic.map _)]

theorem val_inf_place (hW : W ∈ span F univ {e}ᶜ) (s : ℕ) (c : ℝ) : val (W ⊓ (place G s e).sub (F c)) = val W * val (F 0) := by
  have := h.thick
  rw [h.indep s univ {e}ᶜ W (span_mono (subset_insert _ _) subset_rfl hW) _ (place_mem (mem_insert _ _) (by simp) c),
    Embedding.val_sub, h.algebraic.val_eq c 0]

variable (ne : s ≠ s')
include ne

theorem val_add (hW : W ∈ span F univ {e}ᶜ) (c : ℝ) :
    val (W ⊓ pair true s s' (F c) e) + val (W ⊓ pair false s s' (F c) e) = 2 * val (F 0) * val W := by
  rw [le_antisymm (h.distributes ne e c W hW) (val_inf_supermodular _ _ _), h.val_inf_place hW, h.val_inf_place hW]; ring

theorem distributes_pair (hW : W ∈ span F univ {e}ᶜ) (hW' : W' ∈ span F univ {e}ᶜ) (b : Bool) (c : ℝ) :
    Distributes W W' (pair b s s' (F c) e) := by
  refine Distributes.rotate (distributes_iff_val.2 ?_)
  have super b := val_inf_supermodular (pair b s s' (F c) e) W W'
  simp only [inf_comm (pair _ _ _ _ _)] at super ⊢
  cases b <;> linarith [super true, super false, h.val_add ne hW c, h.val_add ne hW' c, h.val_add ne (sup_mem hW hW') c,
    h.val_add ne (inf_mem hW hW') c, congrArg (2 * val (F 0) * ·) (val_sup_add_val_inf W W')]

theorem inner_mean (hW : W ∈ span F univ (Iio e)) (b : Bool) (c : ℝ) :
    ⟪.indicator W, mean b s s' (F c)⟫ = val (W ⊓ pair b s s' (F c) e) := by
  refine tendsto_nhds_unique (((continuous_inner_right _).tendsto _).comp (tendsto_mean b s s' (F c) (add_left_injective e)))
    (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun n pos => ?_))
  have mem k j : atLeast (fun k => pair b s s' (F c) (k + e)) k j ∈ span F univ {k + e}ᶜ :=
    atLeast_mem (fun i lt => pair_mem (mem_univ _) (mem_univ _) (by simpa using lt.ne) c) j
  have same k : val (W ⊓ pair b s s' (F c) (k + e)) = val (W ⊓ pair b s s' (F c) e) := val_inf_pair hW (by simp) (by simp)
  simp only [Function.comp]
  rw [inner_runningMean, inner_runningSum_eq (fun k => pair b s s' (F c) (k + e)) W fun k j => h.distributes_pair ne
    (inf_mem (mem_fresh (span_mono subset_rfl (Iio_subset_Iio (Nat.le_add_left e k)) hW)) (mem k j)) (mem k _) b c]
  simp [same, pos.ne']

theorem inner_add (hW : W ∈ closure (span F univ univ)) (c c' : ℝ) :
    ⟪.indicator W, mean true s s' (F c)⟫ + ⟪.indicator W, mean false s s' (F c')⟫ = 2 * val (F 0) * val W := by
  refine closure_minimal (fun W hW => ?_) (isClosed_eq ((RealFiltration.continuous_inner_indicator _).add
    (RealFiltration.continuous_inner_indicator _)) (continuous_const.mul continuous_val)) hW
  obtain ⟨e, hW⟩ := exists_bound hW
  have := h.thick
  have sum := h.val_add ne (mem_fresh hW)
  have le c c' : 2 * val (F 0) * val W ≤ val (W ⊓ pair true s s' (F c) e) + val (W ⊓ pair false s s' (F c') e) :=
    le_of_forall_pos_le_add fun ε pos => by
      have ev b c := eventually_val_inf_le (h.algebraic_pair b s s' e) W c (by positivity : 0 < ε / 8)
      obtain ⟨x, a, b⟩ := ((ev true c).and (ev false c')).exists
      linarith [sum x]
  change ⟪.indicator W, mean true s s' (F c)⟫ + ⟪.indicator W, mean false s s' (F c')⟫ = 2 * val (F 0) * val W
  rw [h.inner_mean ne hW, h.inner_mean ne hW]
  linarith [le c c', le c' c, sum c, sum c']

theorem inner_centred (hW : W ∈ closure (span F univ univ)) (c c' : ℝ) :
    ⟪.indicator W, (mean true s s' (F c)).translate (-val (F 0))⟫ + ⟪.indicator W, (mean false s s' (F c')).translate (-val (F 0))⟫ = 0 := by
  simp only [RealFiltration.inner_translate, RealFiltration.mean_indicator]; linarith [h.inner_add ne hW c c']

theorem inner_filt {w : RealFiltration G.Sub} (hw : ∀ t, w.step t ∈ closure (span F univ univ)) (c c' : ℝ) :
    ⟪w, (mean true s s' (F c)).translate (-val (F 0))⟫ + ⟪w, (mean false s s' (F c')).translate (-val (F 0))⟫ = 0 :=
  inner_add_eq_zero fun S hS => h.inner_centred ne (by
    obtain rfl | rfl | ⟨t, rfl⟩ := hS
    exacts [subset_closure bot_mem, subset_closure top_mem, hw t]) c c'

theorem isOpposite : IsOpposite ((mean true s s' (F 0)).translate (-val (F 0))) ((mean false s s' (F 0)).translate (-val (F 0))) := by
  apply isOpposite_of_inner <;> exact h.inner_filt ne (fun t => by
    rw [RealFiltration.step_translate]; exact step_mean_mem (mem_univ _) (mem_univ _) infinite_univ _ _) 0 0

theorem mean_eq (b : Bool) (c : ℝ) : mean b s s' (F c) = mean b s s' (F 0) := by
  have (d : ℝ) : ⟪mean b s s' (F d), mean b s s' (F c)⟫ = ⟪mean b s s' (F d), mean b s s' (F 0)⟫ := by
    have := h.inner_filt ne (w := mean b s s' (F d)) (step_mean_mem (mem_univ _) (mem_univ _) infinite_univ d)
    simp only [RealFiltration.inner_translate] at this
    cases b <;> linarith [this c 0, this 0 c, this 0 0]
  exact eq_of_inner (this c) (this 0)

theorem htLE_mean (b : Bool) : HtLE (mean b s s' (F 0)) 0 := by
  have (n : ℕ) : ∃ z : RealFiltration G.Sub, dist z (mean b s s' (F 0)) ≤ √(1 / (n + 1)) ∧ HtLE z (1 / (n + 1)) := by
    obtain ⟨Q, -, θ, hθ, inv⟩ := h.algebraic_pair b s s' 0 _ (Nat.one_div_pos_of_nat (n := n))
    obtain ⟨T, near, ht⟩ := (eventually_top.1 inv (log (1 / (n + 1) * θ))).height
    rw [exp_log (by positivity), mul_div_cancel_right₀ _ hθ.ne'] at ht
    refine ⟨_, ?_, (htLE_indicator.2 ht).proj (Sum.inl '' {s, s'} : Set (ℕ ⊕ ℕ))⟩
    rw [← h.mean_eq ne b (log (1 / (n + 1) * θ))]
    exact (Ground.dist_proj_proj_le ..).trans ((RealFiltration.dist_indicator_indicator _ _).trans_le (sqrt_le_sqrt near))
  choose z near ht using this
  have lim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  exact .of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) near (sqrt_zero ▸ lim.sqrt))) lim (.of_forall ht)

end IsRandom

end Frame

end FontaineMazurTheory.Monodromy
