import Gln.Motives.AbelianVarieties.Shtukas.Positivity.Cover.RegularMarks
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace ShtukaTheory.Positive.Cover.Limit
open FiniteCoverTheory.Flags hiding dist_sq_eq gap_dil displ_second clip_apply₂ step_eq_top step_eq_bot inf_apply_le_add_apply gap_eq_integral d1_eq_integral len_eq_integral pair_eq_integral pair_indic Steps clamp quadrilateral d1_sq_le dist_sq_le_d1 dist_sq_eq_calls excess_add_add_le pair_supermodular dist_sq_clamp tendsto_truncation excess_map_add_independent_of_capped
open AbelianMotives.Flags MeasureTheory Filter Topology Set

instance : SecondCountableTopology GalQ := by
  have : Countable Qbar := countable_univ_iff.1 ((Algebraic.countable ℚ Qbar).mono fun x _ => Algebra.IsAlgebraic.isAlgebraic x)
  have : (𝓝 (1 : GalQ)).IsCountablyGenerated := by
    refine HasBasis.isCountablyGenerated (p := fun _ : Finset Qbar => True)
      (s := fun s => ((IntermediateField.adjoin ℚ (s : Set Qbar)).fixingSubgroup : Set GalQ)) ⟨fun V => ?_⟩
    rw [krullTopology_mem_nhds_one_iff]
    constructor
    · rintro ⟨E, f, le⟩
      obtain ⟨s, rfl⟩ := E.fg_of_fg_toSubalgebra (Subalgebra.fg_of_fg_toSubmodule (Module.Finite.iff_fg.1 f))
      exact ⟨s, trivial, le⟩
    · exact fun ⟨s, _, le⟩ => ⟨_, IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x, le⟩
  let := IsTopologicalGroup.rightUniformSpace GalQ
  have : (uniformity GalQ).IsCountablyGenerated := comap.isCountablyGenerated _ _
  infer_instance

section
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {G G' H H' : α → Prop}

def Between (μ : Measure α) (G G' : α → Prop) : Prop :=
  ∃ A : α → Prop, Measurable A ∧ ∀ᵐ ω ∂μ, (G ω → A ω) ∧ (A ω → G' ω)

theorem Between.all {ι : Type} [Countable ι] {G G' : ι → α → Prop} (h : ∀ j, Between μ (G j) (G' j)) : Between μ (∀ j, G j ·) (∀ j, G' j ·) := by
  choose A m h using h
  exact ⟨_, .forall m, (ae_all_iff.2 h).mono fun ω h => ⟨fun a j => (h j).1 (a j), fun a j => (h j).2 (a j)⟩⟩

theorem Between.const (P : Prop) : Between μ (fun _ => P) fun _ => P := ⟨fun _ => P, measurable_const, .of_forall fun _ => ⟨id, id⟩⟩

theorem Between.imp : Between μ H' H → Between μ G G' → Between μ (fun ω => H ω → G ω) fun ω => H' ω → G' ω
  | ⟨_, m, h⟩, ⟨_, m', k⟩ => ⟨_, m.imp m', (h.and k).mono fun ω h => by tauto⟩

theorem Between.le (h : Between μ G G') {η : ENNReal} (k : ∀ A, MeasurableSet A → η ≤ μ A → ∃ ω ∈ A, G ω) :
    μ {ω | ¬G' ω} ≤ η := by
  obtain ⟨A, m, h⟩ := h
  obtain ⟨B, ae, mB, h⟩ := h.exists_measurable_mem
  refine (measure_mono_ae (s := {ω | ¬G' ω}) (t := B ∩ {ω | ¬A ω}) (Eventually.mono ae fun ω b n => ⟨b, fun a => n ((h ω b).2 a)⟩)).trans
    (le_of_not_ge fun le => ?_)
  obtain ⟨ω, a, g⟩ := k _ (mB.inter m.not.setOf) le
  exact a.2 ((h ω a.1).1 g)

end

variable {W : HeightedPlaceSystem} {X : Colours W}

section
variable {Ω : Type} {μ : Measure W.Place} {C : ℝ → X.Γ → W.Flag Ω} {x s E : ℝ}

def distAt (ω : W.Place) (Δ : ℝ) (y z : W.Flag Ω) : ℝ := dist ((W.red ω Δ).flag y) ((W.red ω Δ).flag z)

def Good (ω : W.Place) (Δ η : ℝ) (V : Set X.Γ) (r : ℝ) (Y Z : ℝ → X.Γ → W.Flag Ω) : Prop :=
  ∃ ν ∈ Icc 1 (1 + η), ∃ γ ∈ V, distAt ω Δ (Y ν γ) (Z ν γ) ≤ r

def Net (C : ℝ → X.Γ → W.Flag Ω) (x E : ℝ) : Prop := ∃ D : Set (W.Flag Ω), D.Countable ∧
  ∀ x' ≥ x, ∀ s > 0, ∀ a, ∃ y ∈ D, ∀ᶠ a' in 𝓝 a, dist (twisted C x' s a') y ≤ E

variable [Finite Ω] [Nonempty Ω]

theorem distAt_le {ω : W.Place} {Δ r : ℝ} {y z y' z' : W.Flag Ω} (h : distAt ω Δ y' z' ≤ r) (a : dist y y' ≤ E)
    (b : dist z z' ≤ E) : distAt ω Δ y z ≤ r + 2 * E :=
  ((dist_triangle4 _ _ _ _).trans (add_le_add_three (((W.red ω Δ).dist_flag_le _ _).trans a) h
    (((W.red ω Δ).dist_flag_le _ _).trans ((dist_comm _ _).trans_le b)))).trans (by linarith)

theorem between_good {Θ : Type} [TopologicalSpace Θ] [MeasurableSpace Θ] [OpensMeasurableSpace Θ] {θ : W.Place → Θ}
    (m : Measurable θ) (Y : ℝ → X.Γ → W.Flag Ω) (Z : Θ → ℝ → X.Γ → W.Flag Ω) {D : Set (W.Flag Ω)} (c : D.Countable)
    (hY : ∀ ν ≥ 1, ∀ γ, ∃ y ∈ D, dist (Y ν γ) y ≤ E)
    (hZ : ∀ᵐ ω ∂μ, ∀ ν ≥ 1, ∀ γ, ∃ z ∈ D, ∀ᶠ t in 𝓝 (θ ω), dist (Z t ν γ) z ≤ E) (Δ η V r) :
    Between μ (fun ω => Good ω Δ η V r Y (Z (θ ω))) fun ω => Good ω Δ η V (r + 4 * E) Y (Z (θ ω)) := by
  have := c.to_subtype
  have op (P : Θ → Prop) : Measurable fun ω => ∀ᶠ t in 𝓝 (θ ω), P t :=
    (measurableSet_setOfPred.1 (isOpen_setOfPred_eventually_nhds (p := P)).measurableSet).comp m
  refine ⟨fun ω => ∃ y z : D, distAt ω Δ y.1 z.1 ≤ r + 2 * E ∧
    ∀ᶠ t in 𝓝 (θ ω), ∃ ν ∈ Icc 1 (1 + η), ∃ γ ∈ V, dist (Y ν γ) y.1 ≤ E ∧ dist (Z t ν γ) z.1 ≤ E,
    .exists fun y => .exists fun z => .and
      (measurableSet_setOfPred.1 (measurableSet_le (Average.measurable_dist_red W y.1 z.1 measurable_const) measurable_const))
      (op _), hZ.mono fun ω hZ => ⟨?_, ?_⟩⟩
  · rintro ⟨ν, hν, γ, hγ, d⟩
    obtain ⟨y, my, a⟩ := hY ν hν.1 γ
    obtain ⟨z, mz, b⟩ := hZ ν hν.1 γ
    exact ⟨⟨y, my⟩, ⟨z, mz⟩, distAt_le d ((dist_comm _ _).trans_le a) ((dist_comm _ _).trans_le b.self_of_nhds),
      b.mono fun t b => ⟨ν, hν, γ, hγ, a, b⟩⟩
  · rintro ⟨y, z, d, k⟩
    obtain ⟨ν, hν, γ, hγ, a, b⟩ := k.self_of_nhds
    exact ⟨ν, hν, γ, hγ, (distAt_le d a b).trans (by linarith)⟩

theorem Net.graph (n : Net C x E) (hx : 0 ≤ x) (hs : 0 < s) (ae : ∀ᵐ ω ∂μ, 1 ≤ W.char ω) (j : ℕ) (Δ η V r) :
    Between μ (fun ω => Good ω Δ η V r (X.graph x s C) fun ν γ => X.graph x s C ((W.char ω : ℝ) ^ j * ν) (γ * X.lab ω ^ j))
      fun ω => Good ω Δ η V (r + 4 * E) (X.graph x s C) fun ν γ => X.graph x s C ((W.char ω : ℝ) ^ j * ν) (γ * X.lab ω ^ j) := by
  obtain ⟨D, c, n⟩ := n
  have k {ν : ℝ} (h : 1 ≤ ν) := n (ν * x) (le_mul_of_one_le_left hx h) (ν * s) (by positivity)
  refine between_good (θ := fun ω => (W.char ω, X.lab ω)) (W.measurable_char.prodMk (X.measurable.prodMk W.measurable_frob)) _
    (fun t ν γ => X.graph x s C ((t.1 : ℝ) ^ j * ν) (γ * t.2 ^ j)) c (fun ν h γ => ?_) (ae.mono fun ω one ν h γ => ?_) ..
  · rw [graph_eq]
    exact (k h _).imp fun y a => ⟨a.1, a.2.self_of_nhds⟩
  · obtain ⟨z, mz, a⟩ := k (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (n := j) (Nat.one_le_cast.2 one)) h) (1, (γ * X.lab ω ^ j)⁻¹)
    refine ⟨z, mz, ?_⟩
    have ct : Continuous fun t : ℕ × X.Γ => ((1 : X.Γ), (γ * t.2 ^ j)⁻¹) := by fun_prop
    filter_upwards [(ct.tendsto (W.char ω, X.lab ω)).eventually a,
      (continuous_fst.tendsto (W.char ω, X.lab ω)).eventually (p := (· = W.char ω)) (by simp)] with t a e
    rwa [graph_eq, e]

theorem Net.horizontal (n : Net C x E) (hs : 0 < s) {k : ℝ} (hk : 0 < k) {θ : W.Place → X.Γ} (m : Measurable θ) (Δ η V r) :
    Between μ (fun ω => Good ω Δ η V r (fun ν => X.horizontal x (ν * s) C) fun ν γ => X.horizontal x (k * ν * s) C (γ * θ ω))
      fun ω => Good ω Δ η V (r + 4 * E) (fun ν => X.horizontal x (ν * s) C) fun ν γ => X.horizontal x (k * ν * s) C (γ * θ ω) := by
  obtain ⟨D, c, n⟩ := n
  refine between_good m _ (fun t ν γ => X.horizontal x (k * ν * s) C (γ * t)) c (fun ν h γ => ?_) (.of_forall fun ω ν h γ => ?_) ..
  · exact (n x le_rfl (ν * s) (by positivity) (γ, γ⁻¹)).imp fun y a => ⟨a.1, a.2.self_of_nhds⟩
  · have ct : Continuous fun t : X.Γ => (γ * t, (γ * t)⁻¹) := by fun_prop
    exact (n x le_rfl (k * ν * s) (by positivity) _).imp fun y a => ⟨a.1, (ct.tendsto (θ ω)).eventually a.2⟩

theorem Net.move (n : Net C x E) (hx : 0 ≤ x) (hs : 0 < s) (e : Equiv.Perm Ω) (Δ η V r) :
    Between μ (fun ω => Good ω Δ η V r (X.graph x s C) fun ν γ => W.move e (X.graph x s C ν γ))
      fun ω => Good ω Δ η V (r + 4 * E) (X.graph x s C) fun ν γ => W.move e (X.graph x s C ν γ) := by
  obtain ⟨D, c, n⟩ := n
  have k {ν : ℝ} (h : 1 ≤ ν) (γ) : ∃ y ∈ D, dist (X.graph x s C ν γ) y ≤ E := by
    rw [graph_eq]
    exact (n _ (le_mul_of_one_le_left hx h) (ν * s) (by positivity) _).imp fun y a => ⟨a.1, a.2.self_of_nhds⟩
  exact between_good (θ := fun _ => (0 : ℕ)) measurable_const _ (fun _ ν γ => W.move e (X.graph x s C ν γ))
    (c.union (c.image (W.move e))) (fun ν h γ => (k h γ).imp fun y a => ⟨.inl a.1, a.2⟩) (.of_forall fun _ ν h γ =>
      let ⟨y, m, d⟩ := k h γ; ⟨_, .inr ⟨y, m, rfl⟩, .of_forall fun _ => (W.dist_move ..).trans_le d⟩) ..

theorem between_fixed (fin : ∀ u, (range (C u)).Finite) {ρ : ℝ} (hρ : 0 < ρ)
    (close : ∀ u u' γ γ' σ, |u - u'| + dist γ γ' ≤ ρ → dist (C u (γ, σ)) (C u' (γ', σ)) ≤ E) (Δ r) (e : Equiv.Perm Ω) :
    Between μ (fun ω => ∀ u z, distAt ω Δ (C u z) (W.move e (C u z)) ≤ r)
      fun ω => ∀ u z, distAt ω Δ (C u z) (W.move e (C u z)) ≤ r + 2 * E := by
  have _ (u) := (fin u).to_subtype
  refine ⟨fun ω => ∀ (u : ℚ) (y : range (C u)), distAt ω Δ y.1 (W.move e y.1) ≤ r, .forall fun u => .forall fun y =>
    measurableSet_setOfPred.1 (measurableSet_le (Average.measurable_dist_red W _ _ measurable_const) measurable_const),
    .of_forall fun ω => ⟨?_, fun h u z => ?_⟩⟩
  · rintro h u ⟨_, z, rfl⟩; exact h u z
  · obtain ⟨q, near⟩ := exists_rat_near u hρ
    have d := close u q z.1 z.1 z.2 (by simpa using near.le)
    exact distAt_le (h q ⟨_, z, rfl⟩) d ((W.dist_move ..).trans_le d)

theorem net_of {N : Subgroup GalQ} {ρ B : ℝ} (sim : ∀ u, X.Simple N (C u)) (sz : ∀ u z, ‖C u z‖ ≤ B) (hρ : 0 < ρ)
    (close : ∀ u u' γ γ' σ, |u - u'| + dist γ γ' ≤ ρ → dist (C u (γ, σ)) (C u' (γ', σ)) ≤ E) (hE : 0 < E) (hx : 0 < x)
    (us : ∀ x' ≥ x, Usable X (Galois.window ∅ x')) : Net C x (2 * E) := by
  let F (T) (p : ℝ × ℝ × X.Γ × X.Γ) := avgOn X T p.2.1 (placed C p.1 p.2.2)
  have key (T) (p : ℝ × ℝ × X.Γ × X.Γ) (h : Usable X T ∧ 0 < p.1 ∧ 0 < p.2.1) : ∀ᶠ p' in 𝓝 p, dist (F T p') (F T p) ≤ 2 * E := by
    obtain ⟨u, x0, s0⟩ := h
    have x0' := x0.ne'
    have s1 : p.2.1 / p.2.1 ≠ 0 := by positivity
    have e₁ (q : ℕ) : ∀ᶠ p' : ℝ × ℝ × X.Γ × X.Γ in 𝓝 p,
        |q / p'.1 - q / p.1| + (dist p'.2.2.1.1 p.2.2.1.1 + dist p'.2.2.2.1 p.2.2.2.1) < ρ :=
      ContinuousAt.eventually_lt (by fun_prop (disch := assumption)) continuousAt_const (by simpa)
    have e₂ : ∀ᶠ p' : ℝ × ℝ × X.Γ × X.Γ in 𝓝 p, 2 * B * |Real.log (p'.2.1 / p.2.1)| < E :=
      ContinuousAt.eventually_lt (by fun_prop (disch := assumption)) continuousAt_const (by simpa)
    have e₃ : ∀ᶠ p' : ℝ × ℝ × X.Γ × X.Γ in 𝓝 p, 0 < p'.2.1 := continuousAt_const.eventually_lt (by fun_prop) s0
    have e₄ {f : ℝ × ℝ × X.Γ × X.Γ → GalQ} (c : Continuous f) : ∀ᶠ p' in 𝓝 p, (f p : GalQ ⧸ N) = f p' :=
      (((sim 0).isOpen.preimage (c.const_mul (f p)⁻¹)).eventually_mem (by simp)).mono fun _ => QuotientGroup.eq.2
    filter_upwards [T.eventually_all.2 fun q _ => e₁ q, e₂, e₃, e₄ (f := (·.2.2.1.2)) (by fun_prop),
      e₄ (f := (·.2.2.2.2)) (by fun_prop)] with p' e₁ e₂ e₃ a b
    rw [two_mul]
    refine (dist_triangle _ _ _).trans (add_le_add (u.dist_le e₃ (visible_placed sim _ _) (visible_placed sim p.1 p.2.2)
      fun ω m => ?_) ((u.dist_scale s0 e₃ (visible_placed sim _ _) fun _ => sz _ _).trans e₂.le))
    have := (sim 0).normal
    have l := (sim (W.char ω / p'.1)).level (p'.2.2.1.1 * X.g ω * p'.2.2.2.1) (p.2.2.1.2 * W.frob ω * p.2.2.2.2) _
      (QuotientGroup.eq (a := p.2.2.1.2 * W.frob ω * p.2.2.2.2) (b := p'.2.2.1.2 * W.frob ω * p'.2.2.2.2) |>.1
        (by simp only [QuotientGroup.mk_mul, a, b]))
    rw [mul_inv_cancel_left] at l
    refine (congrArg (dist · _) l).trans_le (close _ _ _ (p.2.2.1.1 * X.g ω * p.2.2.2.1) _ (le_trans ?_ (e₁ _ m).le))
    gcongr
    exact (dist_triangle _ (p.2.2.1.1 * X.g ω * p'.2.2.2.1) _).trans (by simp)
  choose t _ c sub using fun T => TopologicalSpace.countable_cover_nhdsWithin
    (s := {p : ℝ × ℝ × X.Γ × X.Γ | Usable X T ∧ 0 < p.1 ∧ 0 < p.2.1})
    fun p h => nhdsWithin_le_nhds (key T p h).eventually_nhds
  refine ⟨⋃ T, F T '' t T, countable_iUnion fun T => (c T).image _, fun x' le s hs a => ?_⟩
  obtain ⟨p, m, h⟩ := mem_iUnion₂.1 (sub _ (a := (x', s, a)) ⟨us x' le, hx.trans_le le, hs⟩)
  exact ⟨_, mem_iUnion.2 ⟨_, p, m, rfl⟩, ((show Continuous fun a : X.Γ × X.Γ => (x', s, a) by fun_prop).tendsto a).eventually h⟩

end

theorem uniform_net {I : Index} {Ω : I → Type} [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)] {μ ε : ℝ} {x : I → ℝ}
    {C : ∀ i, ℝ → X.Γ → W.Flag (Ω i)} (h : X.Regular μ C) (m : X.Means) (hx : Tendsto x I.𝒰 atTop) (hε : 0 < ε) :
    ∀ᶠ i in I.𝒰, Net (C i) (x i) (2 * (ε * √(I.U i))) := by
  obtain ⟨K, -, sz⟩ := uniform_size h
  obtain ⟨N, sim, -⟩ := h.simple
  filter_upwards [sz, uniform_close h hε, hx.eventually_gt_atTop 0, hx.eventually_forall_ge_atTop (usable_window m)]
    with i sz close x0 us
  exact net_of (sim i) sz (Real.exp_pos _) close (mul_pos hε (I.sqrt_pos i)) x0 us

end ShtukaTheory.Positive.Cover.Limit
