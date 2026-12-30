import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.Barycentre
import Gln.Reciprocity.FontaineMazur.Registers.Model
import Gln.Reciprocity.FontaineMazur.Local.Fibres.SharpCells.SmoothingLimit

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice RealFiltration
open scoped NNReal CatZeroCone RealInnerProductSpace

namespace FontaineMazurTheory.Local

open Cover

open Registers Step

theorem IsStepMarking.isPoint_stepEta {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} [Registers G]
    {g : Gauge K} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {u₀ M : ℝ} (hz : IsStepMarking g u₀ M z) (T : Sites K Λ)
    {Ω : Type} [Finite Ω] [Nonempty Ω] {P : Placement Ω} (h : ∀ w, IsPoint P (z w)) (X : Pt K) : IsPoint P (T.stepEta z X) := by
  classical
  rw [hz.stepEta_eq, Sites.simpleCentre, barycentre_congr (x' := fun a => if IsPoint P a then a else z 1)
    (SimpleFunc.forall_mem_range.2 fun v => by simpa [h] using .refl _ _)]
  exact (isSubcone_isPoint P).2 _ _ (isPoint_barycentre (T.apart_fibres _ (T.integrable_stripDepth ..)
    (T.stripDepth_nonneg _ _ _)) fun a => by split_ifs with k; exacts [k, h 1])

theorem Step.exists_powers (M₀ : ℝ) (k : ℕ) : ∃ C : ℕ, ∀ M : ℝ, 2 ≤ M → ∃ m L : ℝ, M ≤ m ∧ M₀ ≤ m ∧ 1000 ≤ m ∧
    (∀ n ≤ k, m ^ n ≤ L) ∧ M ^ C = L ^ 3 := by
  obtain ⟨n, lt⟩ := pow_unbounded_of_one_lt (max M₀ 1000) one_lt_two
  refine ⟨(n + 1) * k * 3, fun M two => ?_⟩
  have : max M₀ 1000 ≤ M ^ (n + 1) := 
    lt.le.trans ((pow_le_pow_right₀ one_le_two n.le_succ).trans (pow_le_pow_left₀ zero_le_two two _))
  obtain ⟨a, b⟩ := max_le_iff.1 this
  exact ⟨_, _, le_self_pow₀ (by linarith) n.succ_ne_zero, a, b, fun _ => pow_le_pow_right₀ (le_trans (by norm_num) b),
    by rw [pow_mul, pow_mul]⟩

structure StepFibres {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} (T : Sites K Λ) (bad : Finset ℕ)
    (z : SimpleFunc (Pt K) (RealFiltration G.Sub)) (u₀ u M L : ℝ) (h : Pt K → RealFiltration G.Sub) : Prop where
  eq_stepEta : L * exp u₀ ≤ exp u → h = T.stepEta z
  isPoint : ∀ [Registers G] {Ω : Type} [Finite Ω] [Nonempty Ω] {P : Placement Ω}, (∀ w, IsPoint P (z w)) →
    ∀ x, IsPoint P (h x)
  htLE : ∀ x ∈ strip u (u + 1), HtLE (h x) (L * (exp u + exp u₀))
  norm : volume {x ∈ strip u (u + 1) | ¬∀ᶠ X in comap Pt.u atTop, |‖h x‖ - ‖T.stepEta z X‖| ≤ M⁻¹} ≤ .ofReal M⁻¹
  agrees : ∀ {δ : T.Place → ℝ} {j : T.Place → ℕ} {δ₀ : ℝ}, Measurable δ → Integrable δ → Measurable j →
    (∀ v, δ v ∈ Icc 0 δ₀) → L * δ₀ ≤ exp u →
    (∀ v, 0 < δ v → (T.prime v).Prime ∧ T.prime v ∉ bad ∧ 1 ≤ j v ∧ L * exp u₀ ≤ T.prime v ^ j v * exp u) →
    L * (1 + exp (u₀ - u)) * δ₀ ≤ ∫ v, δ v ∨ L * exp u₀ ≤ exp u ∧ δ₀ ≤ M * ∫ v, δ v →
    volume {x ∈ strip u (u + 1) | ¬T.AgreesOn δ (h x) (fun v => T.stepEta z (T.frob v ^ j v * x)) M⁻¹} ≤ .ofReal M⁻¹

theorem exists_stepFibres : ∃ C : ℕ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    {T : Sites K Λ} {𝒞 : T.Curves G g} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {u₀ M : ℝ}, 𝒞.BoundedBy M →
    IsStepMarking g u₀ M z → ∀ u, ∃ h, ∀ L ≥ M ^ C, StepFibres T 𝒞.bad z u₀ u M L h := by
  obtain ⟨k₁, M₁, far⟩ := exists_far
  obtain ⟨k₂, M₂, near⟩ := exists_isShell
  obtain ⟨C, powers⟩ := exists_powers (max M₁ M₂) (k₁ + k₂ + 6)
  refine ⟨C, fun {K _ _ Λ G g T 𝒞 z u₀ M} b hz u => ?_⟩
  obtain ⟨m, L, le, large, hm, hL, eq⟩ := powers M b.two_le
  have M0 : 0 < M := two_pos.trans_le b.two_le
  have inv := inv_anti₀ M0 le
  replace b := boundedBy_mono b le
  replace hz := hz.mono le
  have mL : 1000 * m ≤ L := by linarith [hL 2 (by omega), big hm 1 2]
  have L1 : 1000 ≤ L := by linarith
  have L0 : 0 < L := by positivity
  have L12 := big L1 1 2
  have LevelSatakeConductor := big L1 2 3
  have deep {L' δ₀} (h : L ^ 3 ≤ L') (h₀ : 0 ≤ δ₀) (k : L' * δ₀ ≤ exp u) : 2 * δ₀ ≤ exp u / L := by
    rw [le_div_iff₀ L0]; linarith [mul_le_mul_of_nonneg_right (show 2 * L ≤ L' by linarith) h₀]
  rw [eq]
  by_cases! hu : L * exp u₀ ≤ exp u
  · have S := (far b (le_of_max_le_left large) hm hz (hL _ (by omega))).1 u hu
    refine ⟨_, fun L' hL' => ⟨fun _ => rfl, fun h => hz.isPoint_stepEta T h,
      fun x hx => (hz.htLE_stepEta T x (by positivity)).mono ?_, S.norm hm L0 inv,
      fun {δ j δ₀} meas int mj mem top good total => S.agrees hm L0 inv ⟨meas, int, mj, mem, fun v pos => ?_⟩
        fun h₀ => ⟨deep hL' h₀ top, ?_⟩⟩⟩
    · grw [Pt.freq, hx.2, exp_add, exp_one_lt_three, show m + 1 ≤ 2 * m by linarith,
        ← show 1200 * m ^ 4 ≤ L' by linarith [hL 4 (by omega)], ← exp_nonneg u₀]
      linarith
    · obtain ⟨p, a, b, -⟩ := good v pos
      exact ⟨p, a, b, le_mul_of_one_le_left (exp_nonneg u) (one_le_pow₀ (mod_cast p.one_le))⟩
    · have I0 := integral_nonneg (μ := volume) (f := δ) fun v => (mem v).1
      have : δ₀ ≤ m * ∫ v, δ v := total.elim (fun h => (le_mul_of_one_le_left h₀
        (one_le_mul_of_one_le_of_one_le (by linarith) (by simp [exp_nonneg]))).trans
          (h.trans (le_mul_of_one_le_left I0 (by linarith)))) fun h => h.2.trans (by gcongr)
      grw [this]
      linarith [mul_le_of_le_one_left I0 (show 2 * (m ^ 2 * m⁻¹ ^ 3) ≤ 1 by linarith [cancel hm 2 1, small hm 0 1])]
  obtain ⟨h, S, spec⟩ := near b (le_of_max_le_right large) hm hz (hL _ (by omega)) u
  refine ⟨h, fun L' hL' => ?_⟩
  have no : ¬L' * exp u₀ ≤ exp u := (hu.trans_le (by gcongr; linarith)).not_ge
  refine ⟨(absurd · no), fun k x => (spec x).2 (hz.isPoint_stepEta T k), fun x _ => (spec x).1.mono (by gcongr; linarith),
    S.norm hm L0 inv, fun {δ j δ₀} meas int mj mem top good total => S.agrees hm L0 inv
      ⟨meas, int, mj, mem, fun v pos => ?_⟩ fun h₀ => ⟨deep hL' h₀ top, le_trans ?_ (total.resolve_right (no ·.1))⟩⟩
  · obtain ⟨p, a, b, c⟩ := good v pos
    refine ⟨p, a, b, le_trans ?_ c⟩
    grw [hu, ← show L ^ 2 + L ≤ L' by linarith]; linarith
  · grw [show 2 * m ≤ L by linarith, ← show L ^ 2 ≤ L' by linarith]; linarith

theorem isRegular_stepEta : ∃ C : ℕ, ∀ {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {g : Gauge K}
    {T : Sites K Λ} {𝒞 : T.Curves G g} {z : SimpleFunc (Pt K) (RealFiltration G.Sub)} {u₀ M : ℝ}, 𝒞.BoundedBy M →
    IsStepMarking g u₀ M z → T.IsRegular g M⁻¹ (M ^ C) (T.stepEta z) := by
  obtain ⟨k, M₁, far⟩ := exists_far
  obtain ⟨C, powers⟩ := exists_powers M₁ (k + 1)
  refine ⟨C, fun {K _ _ Λ G g T 𝒞 z u₀ M} b hz => ?_⟩
  obtain ⟨m, L, le, large, hm, hL, eq⟩ := powers M b.two_le
  have M0 : 0 < M := two_pos.trans_le b.two_le
  have inv := inv_anti₀ M0 le
  replace hz := hz.mono le
  have L1 : 1000 ≤ L := by linarith [hL 1 (by omega)]
  have pos n : 0 < m⁻¹ ^ n := by positivity
  have six : 3 * m⁻¹ ^ 6 ≤ M⁻¹ := by linarith [small hm 1 6, pos 6]
  have r0 : 0 < (L ^ 3)⁻¹ := by positivity
  have r1 : 1000 * (L ^ 3)⁻¹ ≤ L⁻¹ := by simpa using small L1 1 3
  have r2 := small L1 0 1
  have L13 := big L1 1 3
  obtain ⟨Z, mem, steady, bounded, vol⟩ := (far (boundedBy_mono b le) large hm hz (hL _ (by omega))).2
  obtain ⟨u₁, mem⟩ := eventually_atTop.1 (eventually_comap.1 mem)
  replace mem (X : Pt K) (h : u₁ ≤ X.u) : X ∈ Z := mem _ h X rfl
  rw [eq]
  have cont (x x' : Pt K) (h : u₁ + 1 ≤ x.u) (near : g.dist x x' ≤ (L ^ 3)⁻¹) :=
    steady x (mem x (by linarith)) x' (mem x' (by linarith [(Gauge.u_mem_of_dist_le near).1])) (by linarith)
  refine ⟨by positivity, by linarith, ⟨25 * (m + 1) ^ 4, u₁, fun x h => ?_⟩, ⟨_, fun x x' h k => (cont x x' h k).trans six⟩, ?_⟩
  · obtain ⟨y, b, near⟩ := bounded x (mem x h)
    exact ⟨_, (Step.dist_truncate_le (b.mono (Real.le_coe_toNNReal L))).trans (by linarith [pos 6]),
      (isBounded_truncate ..).mono (by rw [Real.coe_toNNReal] <;> linarith), (hz.htLE_stepEta T x (by positivity)).truncate _⟩
  have ball := Gauge.volume_real_ball_pos' (g := g) (x := 1) r0
  obtain ⟨u₂, vol⟩ := eventually_atTop.1 (vol _ (half_pos ball))
  refine ⟨max u₁ u₂ + 1, fun x hx e he => ?_⟩
  have h₁ := le_max_left u₁ u₂
  obtain ⟨x', near, f⟩ : ∃ x', g.dist x x' < (L ^ 3)⁻¹ ∧ IsFibreOn g T 𝒞.bad (T.stepEta z) Z x' (T.stepEta z x') L⁻¹
      (exp (x.u - 1 / 2)) (exp (x.u - 1 / 2) / L) (m⁻¹ ^ 3) (m⁻¹ ^ 3) := by
    by_contra! k
    refine (half_lt_self ball).not_ge (ENNReal.toReal_le_of_le_ofReal (half_pos ball).le ?_)
    rw [← g.volume_ball x]
    refine le_trans (measure_mono fun y h => ?_) (vol (x.u - 1 / 2) (by linarith [le_max_right u₁ u₂]))
    obtain ⟨a, b⟩ := Gauge.ball_subset_strip h
    exact ⟨⟨by linarith, by linarith⟩, mem y (by linarith), k y h⟩
  have δ0 : 0 < x.freq / L ^ 3 := by positivity
  have δ1 : x.freq / L ^ 3 ≤ exp (x.u - 1 / 2) / L := by
    rw [exp_sub, div_div, Pt.freq]
    gcongr
    grw [show (1 / 2 : ℝ) ≤ 1 by norm_num, exp_one_lt_three]; linarith
  refine ⟨max (x.u + M + 1) (x.freq / L ^ 3 * m⁻¹ ^ 3 * (22 * m ^ 2) ^ 2 / e), fun X hX A meas fin spec => ?_⟩
  obtain ⟨hX, hX'⟩ := max_le_iff.1 hX
  have t : Takes g T 𝒞.bad x' X L⁻¹ A := ⟨meas, fin, fun v hv => by
    obtain ⟨p, k⟩ := spec v hv
    refine ⟨p, fun bad => ?_, 1, le_rfl, ?_⟩
    · have : X.u ≤ log (T.prime v) + x.u + (L ^ 3)⁻¹ := (Gauge.u_mem_of_dist_le k).2
      linarith [b.bad_le _ bad, log_le_self (T.prime v).cast_nonneg]
    · grw [pow_one, g.dist_triangle _ (T.frob v * x), g.dist_mul_left, g.dist_comm x']; linarith⟩
  have d0 := t.nonneg δ0.le
  obtain few | many := le_or_gt (volume.real A) (m⁻¹ ^ 3)
  · have k := defect_le_dist_sq d0 (T.stepEta z X) (T.stepEta z x)
    have : dist (T.stepEta z X) (T.stepEta z x) ≤ 22 * m ^ 2 := by
      have : _ ≤ ‖T.stepEta z X‖ + ‖T.stepEta z x‖ := dist_triangle_right (T.stepEta z X) (T.stepEta z x) 0
      linarith [Step.norm_add_le (T := T) hz hm X,
        Step.norm_add_le (T := T) hz hm x]
    grw [t.size_eq, this, few, (div_le_iff₀' he).1 hX', show X.u ≤ X.freq by linarith [add_one_le_exp X.u, show X.freq = exp X.u from rfl]] at k
    exact le_add_of_nonneg_of_le (by positivity) (by linarith [defect_nonneg d0 (T.stepEta z X) (T.stepEta z x)])
  · have c := (t.lower (f.close (mem X (by linarith)) (exp_le_exp.2 (by linarith)) t many) δ0 δ1).symm.move d0 hz hm
      (by linarith [small hm 0 3]) ((dist_self _).trans_le (by positivity))
      ((dist_comm ..).trans_le (cont x x' (by linarith) near.le))
    rw [← t.size_eq]
    exact le_add_of_le_of_nonneg ((c.mono d0 (by grw [← inv]; linarith [small hm 2 3, pos 3])).defect_le d0) (by positivity)

end FontaineMazurTheory.Local
