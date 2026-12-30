import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.Defs
import Gln.Reciprocity.FontaineMazur.Local.Fibres.Gauge
import Gln.Reciprocity.FontaineMazur.Local.WeilGroups.TriangleInequality
import Gln.Reciprocity.FontaineMazur.Ground.Lattice.Chart

noncomputable section

open MeasureTheory Set Real Filter

namespace FontaineMazurTheory.Local.Principle

section

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ} {Z : Set X} {a : ℝ}

theorem mul_real_le_integral (hf : Integrable f μ) (nonneg : 0 ≤ f) (pos : 0 < a) (le : ∀ w ∈ Z, a ≤ f w) :
    a * μ.real Z ≤ ∫ w, f w ∂μ :=
  (mul_le_mul_of_nonneg_left (measureReal_mono le (hf.measure_ge_lt_top pos).ne) pos.le).trans
    (mul_meas_ge_le_integral_of_nonneg (.of_forall nonneg) hf a)

theorem setIntegral_le_mul_real (fin : μ Z ≠ ⊤) (le : ∀ w ∈ Z, f w ∈ Icc 0 a) : ∫ w in Z, f w ∂μ ≤ a * μ.real Z :=
  (le_abs_self _).trans (norm_setIntegral_le_of_norm_le_const (f := f) fin.lt_top fun w hw =>
    (abs_of_nonneg (le w hw).1).trans_le (le w hw).2)

theorem integral_le_mul_real (fin : μ Z ≠ ⊤) (le : ∀ w, f w ∈ Icc 0 a) (mem : ∀ w, f w ≠ 0 → w ∈ Z) :
    ∫ w, f w ∂μ ≤ a * μ.real Z := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun w => not_imp_comm.1 (mem w)]
  exact setIntegral_le_mul_real fin fun w _ => le w

end

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {G : Ground Λ} {T : Sites K Λ} {g : Gauge K}
  {𝒱 : Set T.Place} {D E : Pt K → ℝ} {Z : Set (Pt K)} {a b r ϱ A : ℝ}

structure IsBand (𝒱 : Set T.Place) : Prop where
  measurable : MeasurableSet 𝒱
  pos : 0 < volume.real 𝒱

namespace IsBand

variable (h : IsBand 𝒱)
include h

theorem ne_top : volume 𝒱 ≠ ⊤ := (ENNReal.toReal_pos_iff.1 h.pos).2.ne

theorem integrable (a : ℝ) : Integrable (𝒱.indicator fun _ => a) :=
  (integrableOn_const h.ne_top).integrable_indicator h.measurable

theorem size_depth : size (T.depth 𝒱) = volume.real 𝒱 :=
  (T.chart.size_indicator (f := fun _ => 1) (integrableOn_const h.ne_top) h.measurable).trans (by simp)

theorem depth_pos : 0 < T.depth 𝒱 :=
  (T.chart.nonneg (h.integrable 1) (indicator_nonneg (by simp))).lt_of_ne' fun e =>
    h.pos.ne' (h.size_depth.symm.trans ((congrArg size e).trans (map_zero _)))

theorem smul_depth (a : ℝ) : a • T.depth 𝒱 = T.chart (𝒱.indicator fun _ => a) :=
  (T.chart.indicator_const h.measurable h.ne_top a).symm

theorem le_chart {f : T.Place → ℝ} (hf : Integrable f) (nonneg : 0 ≤ f) (le : ∀ v ∈ 𝒱, a ≤ f v) :
    a • T.depth 𝒱 ≤ T.chart f :=
  (h.smul_depth a).trans_le (T.chart.mono (h.integrable a) hf (indicator_le' le fun v _ => nonneg v))

end IsBand

theorem IsLip.isDivisor (h : IsLip g A D) : g.IsDivisor D := ⟨h.1, h.2, _, h.3⟩

theorem IsLip.mono (h : IsLip g A D) {A' : ℝ} (le : A ≤ A') : IsLip g A' D := ⟨h.1, h.2, h.3.mono le⟩

theorem eventually_isLip (h : g.IsDivisor D) : ∀ᶠ A in atTop, IsLip g A D :=
  let ⟨A, lip⟩ := h.lipschitz
  (eventually_ge_atTop A).mono fun _ le => ⟨h.1, h.2, lip.mono le⟩

theorem isDivisor_left (h : g.IsDivisor D) (x : Pt K) : g.IsDivisor (Cover.left x D) :=
  let ⟨A, lip⟩ := h.lipschitz
  ⟨fun y => h.nonneg (x⁻¹ * y), h.hasCompactSupport.comp_homeomorph (.mulLeft x⁻¹), A,
    fun y z => by simpa [Cover.left] using lip (x⁻¹ * y) (x⁻¹ * z)⟩

theorem mem_tsupport_left {x w : Pt K} : w ∈ tsupport (Cover.left x D) ↔ x⁻¹ * w ∈ tsupport D :=
  Set.ext_iff.1 (tsupport_comp_eq_preimage D (.mulLeft x⁻¹)) w

theorem integral_left (x : Pt K) (D : Pt K → ℝ) : ∫ w, Cover.left x D w = ∫ w, D w := integral_mul_left_eq_self D _

theorem green_nonneg (h : 0 ≤ D) (x : Pt K) : 0 ≤ T.green D x := fun _ =>
  mul_nonneg x.frequency_pos₂.le (integral_nonneg fun φ => h (φ * x))

theorem dist_inv (x y : Pt K) : g.dist x⁻¹ y⁻¹ = g.dist x y := by
  rw [← g.dist_mul_left _ _ x, ← g.dist_mul_right _ _ y, g.dist_comm]; simp

theorem dist_mul_le (x y x' y' : Pt K) : g.dist (x * y) (x' * y') ≤ g.dist x x' + g.dist y y' := by
  simpa using g.dist_triangle (x * y) (x' * y) (x' * y')

variable (g) in
theorem isCompact_closedBall (x : Pt K) (r : ℝ) : IsCompact {y | g.dist x y ≤ r} :=
  (isCompact_u_mem _ _).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const) fun _ => Gauge.u_mem_of_dist_le

theorem volume_ball_ne_top (x : Pt K) (r : ℝ) : volume (g.ball x r) ≠ ⊤ :=
  measure_ne_top_of_subset (fun _ h => le_of_lt (α := ℝ) h) (isCompact_closedBall g x r).measure_ne_top

theorem volume_ball_pos (x : Pt K) (pos : 0 < r) : 0 < volume.real (g.ball x r) :=
  ENNReal.toReal_pos ((g.isOpen_ball x r).measure_ne_zero _ ⟨x, by simpa [Gauge.ball]⟩) (volume_ball_ne_top x r)

theorem volume_ball_mono (le : a ≤ b) : volume.real (g.ball 1 a) ≤ volume.real (g.ball 1 b) :=
  measureReal_mono (fun _ h => lt_of_lt_of_le (α := ℝ) h le) (volume_ball_ne_top _ _)

theorem exists_radius {M τ : ℝ} (h : g.Doubling M) (hτ : 0 < τ) (hϱ : 0 < ϱ) (pos : 0 < r) (le : r ≤ 1 / 2)
    (small : ϱ * (M + τ) ≤ τ * r) :
    ∃ ρ, r ≤ ρ ∧ ρ + ϱ ≤ 2 * r ∧ volume.real (g.ball 1 (ρ + ϱ)) ≤ (1 + τ) * volume.real (g.ball 1 ρ) := by
  by_contra! grows
  have v := volume_ball_pos (g := g) 1 pos
  have all (n : ℕ) : n * ϱ ≤ r → (1 + n * τ) * volume.real (g.ball 1 r) ≤ volume.real (g.ball 1 (r + n * ϱ)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      push_cast
      intro hn
      have ge : r ≤ r + n * ϱ := le_add_of_nonneg_right (by positivity)
      rw [show r + (n + 1) * ϱ = r + n * ϱ + ϱ by ring]
      nlinarith [ih (by linarith), grows _ ge (by linarith), volume_ball_mono (g := g) ge]
  have h₁ := (le_div_iff₀ hϱ).1 (Nat.floor_le (div_pos pos hϱ).le)
  have h₂ := (div_lt_iff₀ hϱ).1 (Nat.lt_floor_add_one (r / ϱ))
  have := le_of_mul_le_mul_right (((all _ h₁).trans (volume_ball_mono (by linarith))).trans (h r pos le)) v
  nlinarith

variable (g) in
theorem exists_net (bounded : ∀ z ∈ Z, z.u ∈ Icc a b) (pos : 0 < r) :
    ∃ s : Finset (Pt K), ↑s ⊆ Z ∧ ∀ w ∈ Z, ∃ z ∈ s, g.dist z w < r := by
  obtain ⟨s, sub, fin, cover⟩ := ((isCompact_u_mem a b).closure_of_subset (s := Z) bounded).elim_finite_subcover_image
    (b := Z) (fun z _ => g.isOpen_ball z r) fun w hw => by
      obtain ⟨z, near, hz⟩ := mem_closure_iff.1 hw _ (g.isOpen_ball w r) (by simpa [Gauge.ball])
      exact mem_biUnion hz ((g.dist_comm ..).trans_lt near)
  exact ⟨fin.toFinset, by simpa, fun w hw => by simpa [Gauge.ball] using cover (subset_closure hw)⟩

theorem mem_tsupport_sup {w : Pt K} (h : w ∈ tsupport (D ⊔ E)) : w ∈ tsupport D ∨ w ∈ tsupport E :=
  tsupport_binop_subset max (max_self 0) D E h

variable (g) in
theorem exists_bump (bounded : ∀ z ∈ Z, z.u ∈ Icc a b) (pos : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    ∃ χ, g.IsDivisor χ ∧ (∀ w, χ w ≤ t) ∧ (∀ w ∈ Z, t ≤ χ w) ∧ ∀ w ∈ tsupport χ, ∃ z ∈ Z, g.dist z w < r := by
  classical
  have third : 0 < r / 3 := by positivity
  obtain ⟨s, sub, net⟩ := exists_net g bounded third
  suffices ∃ χ, g.IsDivisor χ ∧ (∀ w, χ w ≤ t) ∧ (∀ z ∈ s, ∀ w, g.dist z w < r / 3 → t ≤ χ w) ∧
      ∀ w ∈ tsupport χ, ∃ z ∈ Z, g.dist z w < r from
    this.imp fun χ ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, fun w hw => (net w hw).elim fun z hz => h₃ z hz.1 w hz.2, h₄⟩
  clear net
  induction s using Finset.induction with
  | empty => exact ⟨0, .zero, fun _ => ht, by simp, by simp⟩
  | insert z s _ ih =>
    rw [Finset.coe_insert, insert_subset_iff] at sub
    obtain ⟨χ, h₁, h₂, h₃, h₄⟩ := ih sub.2
    refine ⟨χ ⊔ t • g.plateau z (r / 3), h₁.sup ((Gauge.isDivisor_plateau third).smul ht),
      fun w => max_le (h₂ w) (mul_le_of_le_one_right ht Gauge.plateau_le_one), Finset.forall_mem_insert .. |>.2
        ⟨fun w hw => le_max_of_le_right (by simp [Gauge.plateau_eq_one third hw.le]),
          fun z hz w hw => le_max_of_le_left (h₃ z hz w hw)⟩, fun w hw => (mem_tsupport_sup hw).elim (h₄ w) fun hw => ?_⟩
    have : g.dist z w ≤ 2 * (r / 3) := closure_minimal (fun y hy =>
      (Gauge.dist_lt_of_plateau_ne third (right_ne_zero_of_mul hy)).le) (isCompact_closedBall g z _).isClosed hw
    exact ⟨z, sub.1, by linarith⟩

theorem HasMeasures.red_le {S : ℝ → (Pt K → ℝ) → G.Sub} (hS : HasMeasures T g S) (hD : g.IsDivisor D) (hE : g.IsDivisor E)
    {Φ : Set (Pt K)} {U t Δ : ℝ} (compact : IsCompact Φ) (pos : 0 < ϱ) (range : ∀ φ ∈ Φ, φ.u ∈ Icc ϱ U) (ht : 0 < t)
    (lt : ∀ φ ∈ Φ, ∀ w ∈ tsupport E, ∀ w', g.dist (φ⁻¹ * w) w' < ϱ → E w + t / w.freq < D w') (band : IsBand 𝒱)
    (mass : ∀ v ∈ 𝒱, .ofReal a ≤ T.kernel v Φ) (le : Δ ≤ t * (exp (-U) * a)) :
    ∀ᶠ d in atTop, (S d D).red (Δ • T.depth 𝒱) ≤ (S d E).red (Δ • T.depth 𝒱) := by
  obtain ⟨f, hf, below, above, near⟩ := exists_bump g (Z := Φ⁻¹) (a := -U) (b := -ϱ)
    (fun z hz => by have := range _ hz; simp at this; constructor <;> linarith) pos ht.le
  have off : IsOff f := ⟨hf.nonneg, hf.continuous, hf.hasCompactSupport, fun one => by
    obtain ⟨z, hz, lt⟩ := near 1 one
    have h₁ := (range _ hz).1
    have h₂ := (le_abs_self _).trans (g.abs_u_sub_le z 1)
    simp at h₁ h₂; linarith⟩
  have away : IsAway Φ := ⟨compact, fun one => pos.not_ge (range 1 one).1⟩
  obtain ⟨A, lD, lf, lE⟩ := ((eventually_isLip hD).and ((eventually_isLip hf).and (eventually_isLip hE))).exists
  have swallows : Swallows D f E := fun ψ hψ w hw => by
    obtain ⟨z, hz, close⟩ := near ψ hψ
    grw [below ψ]
    exact lt _ hz w hw _ (by simpa)
  have e : T.green f 1 = fun v => ∫ φ, f φ ∂T.kernel v := by ext; simp [Sites.green]
  refine (hS.schwarz lD lf lE off swallows).mono fun d h => Bundle.Sub.red_le_of_depth_le h
    (band.le_chart (e ▸ T.integrable_kernel off) (green_nonneg hf.nonneg 1) fun v hv => le.trans ?_)
  have k := T.isLocalKernel v
  have : a ≤ (T.kernel v).real Φ := (ENNReal.ofReal_le_iff_le_toReal (k.ne_top_of_isAway away)).1 (mass v hv)
  grw [e, this, k.exp_mul_le_inv away fun φ hφ => (range φ hφ).2]
  exact mul_real_le_integral (k.integrable_of_isOff off) hf.nonneg ht above

end FontaineMazurTheory.Local.Principle
