import Gln.GaussianModel.Foundations.Galois.NormalBasis.ConjugateSums
import Gln.GaussianModel.Foundations.CurveSquare.Smoothing.SupermodularMaxima

noncomputable section
namespace GaussianFoundations.Galois.Action
open Lin.Sub Filter Topology Set MeasureTheory NNReal
variable {L : Lin} [Sited L] {ι κ : Type} [Finite ι] [Finite κ] {G : Type*} [Group G] [TopologicalSpace G]
  (ρ : Action G L) {A X Y : L.Sub ι} {O : Set G} {S : Set Site} {ε : ℝ}

theorem Tame.sigma {ρ : Action G L} {α : Type} [Finite α] {ι : α → Type} [∀ a, Finite (ι a)] {A : ∀ a, L.Sub (ι a)} (h : ∀ a, ρ.Tame (A a)) :
    ρ.Tame (.sigma A) := fun ε p => by
  have := Fintype.ofFinite α
  obtain ⟨η, p, l⟩ := exists_pos_mul_lt p (Fintype.card α)
  choose Y r e using fun a => h a η p
  refine ⟨.sigma Y, ?_, by simpa using e⟩
  grw [rk_sigma, rk_sigma, Finset.sum_le_sum fun a _ => r a]; simpa [Finset.sum_add_distrib] using l.le

theorem Tame.prod {ρ : Action G L} {B : L.Sub κ} (h : ρ.Tame A) (k : ρ.Tame B) : ρ.Tame (A.prod B) := fun ε p =>
  let ⟨Y, r, e⟩ := h _ (half_pos p); let ⟨Z, s, f⟩ := k _ (half_pos p)
  ⟨Y.prod Z, by rw [rk_prod, rk_prod]; linarith, by simp [e, f]⟩

theorem tame_of_fixed (h : ρ.fixed A) : ρ.Tame A := fun _ p => ⟨A, by linarith, .of_forall fun g => (ρ.fixed_apply.1 h g).le⟩

variable [CompactSpace G]

section
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] {φ ψ : C(G, ℝ≥0)}

omit [Group G] in
private theorem integrable {f : G → ℝ} (c : Continuous f) : Integrable f μ := c.integrable_of_hasCompactSupport (.of_compactSpace f)

private theorem int (φ : C(G, ℝ≥0)) (A Y : L.Sub ι) : Integrable (fun g => φ g * rk (Y ⊓ ρ g A)) μ := integrable μ (by fun_prop)

def weightedOrbitRankVote (A : L.Sub ι) (φ : C(G, ℝ≥0)) : Super (L.Sub ι) where
  P _ := True
  d Y := ∫ g, φ g * rk (Y ⊓ ρ g A) ∂μ
  nonempty := ⟨⊥, trivial⟩
  sup _ := id
  inf _ := id
  super {Y Z} _ _ := by
    rw [← integral_add (int ..) (int ..), ← integral_add (int ..) (int ..)]
    refine integral_mono ((int ..).add (int ..)) ((int ..).add (int ..)) fun g => ?_
    simp only [← mul_add]
    rw [← rk_sup_add_inf]; gcongr _ * (rk ?_ + rk ?_) <;> order
  bounded := ⟨_, fun Y _ => integral_mono (int ..) (ρ.int μ φ A ⊤) fun g => by dsimp only; gcongr; exact le_top⟩
  closed c := isClosed_univ.inter <| isClosed_le continuous_const <| continuous_of_dominated (fun _ => (int ..).1)
    (fun Y => .of_forall fun g => by rw [Real.norm_of_nonneg (mul_nonneg (φ g).coe_nonneg (rk_nonneg _))]; gcongr; exact le_top) (ρ.int μ φ A ⊤)
    (.of_forall fun g => by fun_prop)

theorem vote_d_eq_integral_rk_inf : (ρ.weightedOrbitRankVote μ A φ).d Y = ∫ g, φ g * rk (Y ⊓ ρ g A) ∂μ := rfl

variable [Complete L]

def median (A : L.Sub ι) (φ : C(G, ℝ≥0)) : L.Sub ι := (ρ.weightedOrbitRankVote μ A φ).best (-1)

theorem vote_d_sub_rk_le_median (A Y : L.Sub ι) (φ) : (ρ.weightedOrbitRankVote μ A φ).d Y - rk Y ≤ (ρ.weightedOrbitRankVote μ A φ).d (ρ.median μ A φ) - rk (ρ.median μ A φ) := by
  unfold median; linarith [(ρ.weightedOrbitRankVote μ A φ).H_eq (-1), (ρ.weightedOrbitRankVote μ A φ).le_H (x := Y) trivial (-1)]

theorem le_median (h : (ρ.weightedOrbitRankVote μ A φ).d (ρ.median μ A φ) - rk (ρ.median μ A φ) ≤ (ρ.weightedOrbitRankVote μ A φ).d Y - rk Y) : Y ≤ ρ.median μ A φ :=
  Super.le_best _ trivial (by unfold median at h; rw [Super.gap, Super.H_eq]; linarith)

theorem median_mono (h : ∀ g, φ g ≤ ψ g) : ρ.median μ A φ ≤ ρ.median μ A ψ := by
  set Y := ρ.median μ A φ; set Z := ρ.median μ A ψ
  have : (ρ.weightedOrbitRankVote μ A φ).d Y - (ρ.weightedOrbitRankVote μ A φ).d (Y ⊓ Z) ≤ (ρ.weightedOrbitRankVote μ A ψ).d Y - (ρ.weightedOrbitRankVote μ A ψ).d (Y ⊓ Z) := by
    simp only [vote_d_eq_integral_rk_inf]
    rw [← integral_sub (int ..) (int ..), ← integral_sub (int ..) (int ..)]
    refine integral_mono ((int ..).sub (int ..)) ((int ..).sub (int ..)) fun g => ?_
    simp only [← mul_sub]
    exact mul_le_mul_of_nonneg_right (h g) (sub_nonneg.2 (rk_mono (by order)))
  refine le_sup_left.trans (ρ.le_median μ (Y := Y ⊔ Z) ?_)
  linarith [ρ.vote_d_sub_rk_le_median μ A (Y ⊓ Z) φ, rk_sup_add_inf Y Z, (ρ.weightedOrbitRankVote μ A ψ).super (x := Y) (y := Z) trivial trivial]

theorem median_le_span (h : ∀ g, φ g ≠ 0 → g ∈ O) : ρ.median μ A φ ≤ ρ.span O A := by
  refine inf_eq_left.1 (eq_of_le_of_rk_le inf_le_left ?_)
  have : (ρ.weightedOrbitRankVote μ A φ).d (ρ.median μ A φ ⊓ ρ.span O A) = (ρ.weightedOrbitRankVote μ A φ).d (ρ.median μ A φ) :=
    integral_congr_ae <| .of_forall fun g => by
      by_cases z : φ g = 0
      · simp [z]
      · simp only [inf_assoc, inf_eq_right.2 (ρ.le_span (A := A) (h g z))]
  linarith [ρ.vote_d_sub_rk_le_median μ A (ρ.median μ A φ ⊓ ρ.span O A) φ]

theorem dist_median (e : ∫ g, (φ g : ℝ) ∂μ = 2) (h : ∀ g, φ g ≠ 0 → dist A (ρ g A) ≤ ε) : dist A (ρ.median μ A φ) ≤ 2 * ε := by
  set Y := ρ.median μ A φ
  have : (ρ.weightedOrbitRankVote μ A φ).d Y - (ρ.weightedOrbitRankVote μ A φ).d A ≤ ∫ g, φ g * (ε + (rk Y - rk A - dist A Y) / 2) ∂μ := by
    rw [vote_d_eq_integral_rk_inf, vote_d_eq_integral_rk_inf, ← integral_sub (int ..) (int ..)]
    refine integral_mono ((int ..).sub (int ..)) (integrable μ (by fun_prop)) fun g => ?_
    by_cases z : φ g = 0
    · simp [z]
    simp only [← mul_sub, rk_inf_eq_dist, Emb.rk_eq]
    gcongr _ * ?_; linarith [h g z, dist_triangle_right A Y (ρ g A)]
  rw [integral_mul_const, e] at this
  linarith [ρ.vote_d_sub_rk_le_median μ A A φ]

variable [IsTopologicalGroup G] [μ.IsMulRightInvariant]

theorem apply_median_le {h : G} (l : ∀ g, φ (g * h⁻¹) ≤ ψ g) : ρ h (ρ.median μ A φ) ≤ ρ.median μ A ψ := by
  let χ : C(G, ℝ≥0) := ⟨fun g => φ (g * h⁻¹), by fun_prop⟩
  have e Y : (ρ.weightedOrbitRankVote μ A χ).d (ρ h Y) = (ρ.weightedOrbitRankVote μ A φ).d Y := by
    rw [vote_d_eq_integral_rk_inf, vote_d_eq_integral_rk_inf, ← integral_mul_right_eq_self _ h]
    simp only [χ, ContinuousMap.coe_mk, mul_inv_cancel_right, mul_apply, ← (ρ h).map_inf, Emb.rk_eq]
  refine (ρ.le_median μ ?_).trans (ρ.median_mono μ (φ := χ) l)
  simpa [← e] using ρ.vote_d_sub_rk_le_median μ A (ρ h⁻¹ (ρ.median μ A χ)) φ

theorem tame_median : ρ.Tame (ρ.median μ A φ) := by
  intro ε p
  let V := ρ.weightedOrbitRankVote μ A φ
  obtain ⟨w, r, l : -1 < w⟩ := ((((continuous_rk.tendsto _).comp ((V.tendsto_best (-1)).mono_left
    (nhdsWithin_mono _ Ioi_subset_Ici_self))).eventually_lt_const (lt_add_of_pos_right _ (half_pos p))).and self_mem_nhdsWithin).exists
  obtain ⟨η, q, small⟩ := exists_pos_mul_lt (mul_pos (sub_pos.2 l) (half_pos p)) (μ.real univ * rk A)
  lift η to ℝ≥0 using q.le
  let ψ : C(G, ℝ≥0) := ⟨fun g => φ g + η, by fun_prop⟩
  refine ⟨ρ.median μ A ψ, ?_, ?_⟩
  · have a Y : V.d Y ≤ (ρ.weightedOrbitRankVote μ A ψ).d Y := integral_mono (int ..) (int ..) fun g =>
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right η.2) (rk_nonneg _)
    have b Y : (ρ.weightedOrbitRankVote μ A ψ).d Y - V.d Y ≤ ∫ _, η * rk A ∂μ := by
      rw [vote_d_eq_integral_rk_inf, vote_d_eq_integral_rk_inf, ← integral_sub (int ..) (int ..)]
      refine integral_mono ((int ..).sub (int ..)) (integrable_const _) fun g => ?_
      simpa [ψ, add_mul] using mul_le_mul_of_nonneg_left (rk_mono (inf_le_right : Y ⊓ ρ g A ≤ _)) q.le
    have c := V.mul_excess_le_gap_add_gap (x := ρ.median μ A ψ) (y := V.best w) trivial trivial (-1) w
    rw [V.gap_best, Super.gap, V.H_eq] at c
    simp only [integral_const, smul_eq_mul] at b
    have : exc (ρ.median μ A ψ) (V.best w) ≤ ε / 2 := le_of_mul_le_mul_left (by
      linarith [a (V.best (-1)), b (ρ.median μ A ψ), ρ.vote_d_sub_rk_le_median μ A (V.best (-1)) ψ]) (sub_pos.2 l)
    have r : rk (V.best w) < rk (ρ.median μ A φ) + ε / 2 := r
    linarith [rk_le_rk_add_excess (ρ.median μ A ψ) (V.best w)]
  · refine (isCompact_univ.eventually_forall_of_forall_eventually (P := fun h g => φ (g * h⁻¹) < ψ g) fun g _ =>
      ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simpa [ψ] using q)).mono fun h l => ρ.apply_median_le μ fun g => (l g trivial).le

end

variable [Complete L] [IsTopologicalGroup G]

private theorem exists_median (X : L.Sub ι) (φ : C(G, ℝ≥0)) (n : φ 1 ≠ 0) (h : ∀ g, φ g ≠ 0 → g ∈ O ∧ dist X (ρ g X) ≤ ε) :
    ∃ A, ρ.Tame A ∧ A ≤ ρ.span O X ∧ dist X A ≤ 2 * ε ∧ (∀ S, On S X → On S A) ∧ (φ = 1 → ρ.fixed A) := by
  borelize G
  let μ : Measure G := Measure.haar.inv
  have p : 0 < ∫ g, (φ g : ℝ) ∂μ := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 1) (by fun_prop) (.of_compactSpace _)
    (fun g => (φ g).2) (by simpa)
  obtain ⟨c, e⟩ : ∃ c : ℝ≥0, c * ∫ g, (φ g : ℝ) ∂μ = 2 := ⟨⟨_, (div_pos two_pos p).le⟩, div_mul_cancel₀ _ p.ne'⟩
  let ψ : C(G, ℝ≥0) := ⟨fun g => c * φ g, by fun_prop⟩
  refine ⟨ρ.median μ X ψ, ρ.tame_median μ, ρ.median_le_span μ fun g n => (h g (right_ne_zero_of_mul n)).1,
    ρ.dist_median μ ((integral_const_mul ..).trans e) fun g n => (h g (right_ne_zero_of_mul n)).2,
    fun S ⟨T, l, c, f⟩ => ⟨T, l, c, fun π k => eq_of_le_of_rk_le (ρ.le_median μ ?_) (by simp)⟩,
    fun e => ρ.fixed_apply.2 fun g => eq_of_le_of_rk_le (ρ.apply_median_le μ (by simp [ψ, e])) (by simp)⟩
  have e g Y : rk (perm π Y ⊓ ρ g X) = rk (Y ⊓ ρ g X) := by rw [← (perm π).rk_eq (Y ⊓ _), Hom.map_inf, ← (ρ g).map_perm, f π k]
  simp [vote_d_eq_integral_rk_inf, e]

theorem near_fixed (h : ∀ g, dist X (ρ g X) ≤ ε) : ∃ Y, ρ.fixed Y ∧ dist X Y ≤ 2 * ε :=
  let ⟨A, _, _, d, _, f⟩ := ρ.exists_median (O := univ) X 1 one_ne_zero fun g _ => ⟨trivial, h g⟩; ⟨A, f rfl, d⟩

theorem exists_tame_le (o : On S X) (p : 0 < ε) (h : O ∈ 𝓝 1) : ∃ A, ρ.Tame A ∧ On S A ∧ dist X A < ε ∧ A ≤ ρ.span O X := by
  have d : ∀ᶠ g in 𝓝 1, dist X (ρ g X) < ε / 3 := (continuous_const.dist (ρ.continuous X)).continuousAt.eventually_lt continuousAt_const (by simpa)
  obtain ⟨U, l, u, m⟩ := mem_nhds_iff.1 (inter_mem h d)
  obtain ⟨f, one, zero, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := 1)) u.isClosed_compl (by simpa)
  obtain ⟨A, t, s, d, on, -⟩ := ρ.exists_median (O := O) (ε := ε / 3) X ⟨fun g => ‖f g‖₊, by fun_prop⟩ (by simp [one rfl]) fun g n =>
    And.imp_right le_of_lt (@l g (by_contra fun k => n (by simp [zero k])))
  exact ⟨A, t, on S o, by linarith, s⟩

theorem exists_tame (o : On S X) (p : 0 < ε) : ∃ A, ρ.Tame A ∧ On S A ∧ dist X A < ε :=
  (ρ.exists_tame_le o p univ_mem).imp fun _ h => ⟨h.1, h.2.1, h.2.2.1⟩

variable {ρ}

theorem Faithful.exists_tame (f : ρ.Faithful) (h : O ∈ 𝓝 1) : ∃ (ι : Type) (_ : Finite ι) (A : L.Sub ι), ρ.Tame A ∧ A ≠ ⊥ ∧ ∀ g, ρ g A = A → g ∈ O := by
  suffices ∃ (ι : Type) (_ : Finite ι) (A : L.Sub ι), ρ.Tame A ∧ A ≠ ⊥ ∧ ∀ g ∈ (interior O)ᶜ, ρ g A ≠ A from
    let ⟨ι, _, A, t, n, e⟩ := this; ⟨ι, _, A, t, n, fun g k => interior_subset (by_contra fun m => e g m k)⟩
  refine (isOpen_interior (s := O)).isClosed_compl.isCompact.induction_on ?_ ?_ ?_ fun g m => ?_
  · exact ⟨Unit, inferInstance, ⊤, ρ.tame_of_fixed (by simp), by simp [← rk_eq_zero], by simp⟩
  · exact fun _ _ l ⟨ι, _, A, t, n, e⟩ => ⟨ι, _, A, t, n, fun g m => e g (l m)⟩
  · rintro _ _ ⟨ι, _, A, t, n, e⟩ ⟨κ, _, B, u, -, k⟩
    exact ⟨_, _, _, t.prod u, fun h => n (prod_inj.1 (h.trans prod_bot.symm)).1, fun g m => by rcases m with m | m <;> simp [e g, k g, m]⟩
  obtain ⟨ι, _, X, n⟩ : ∃ (ι : Type) (_ : Finite ι) (X : L.Sub ι), ρ g X ≠ X := by
    by_contra! k; exact m (f g k ▸ mem_interior_iff_mem_nhds.2 h)
  obtain ⟨A, t, -, d⟩ := ρ.exists_tame (on_univ X) (half_pos (dist_pos.2 n))
  have e : ρ g A ≠ A := fun e => by linarith [dist_triangle_right (ρ g X) X A, (ρ g).dist_eq X A, congrArg (dist (ρ g X)) e]
  exact ⟨_, mem_nhdsWithin_of_mem_nhds ((ρ.continuous A).continuousAt.eventually_ne e), ι, _, A, t, fun z => e (by simp [z]), fun _ => id⟩

theorem Faithful.exists_primitive (f : ρ.Faithful) (h : NoSmallSubgroups G) :
    ∃ (ι : Type) (_ : Finite ι) (A : L.Sub ι), ρ.Tame A ∧ ∀ g, ρ g A = A → g = 1 := by
  obtain ⟨O, m, h⟩ := h
  obtain ⟨ι, _, A, t, -, l⟩ := f.exists_tame m
  have e g : g ∈ ρ.fixing (.single A) ↔ ρ g A = A := SubField.single_le (F := .equalizer (ρ g) (.id L))
  exact ⟨ι, _, A, t, fun g k => (h _ fun g k => l g ((e g).1 k)).le ((e g).2 k)⟩

end GaussianFoundations.Galois.Action
