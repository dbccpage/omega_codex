import Gln.Reciprocity.FontaineMazur.Local.MaximumPrinciple.SourceDivisors

noncomputable section

open MeasureTheory Set Real Filter Topology

namespace FontaineMazurTheory.Local.Principle

variable {K : Type} [Group K] [TowerGroup K] {Λ : DepthSpace} {T : Sites K Λ} {g : Gauge K} {D E : Pt K → ℝ} {x : Pt K}
  {B Ψ Z : Set (Pt K)} {ρ s r a b : ℝ}

variable (T) in
def potential (E : Pt K → ℝ) (x : Pt K) (v : T.Place) : ℝ := ∫ φ, E (φ * x) ∂T.kernel v

theorem green_eq (v : T.Place) : T.green E x v = x.freq * potential T E x v := rfl

theorem isOff_translate (hE : g.IsDivisor E) (off : x ∉ tsupport E) : IsOff fun φ => E (φ * x) :=
  ⟨fun φ => hE.nonneg (φ * x), hE.continuous.comp (by fun_prop), hE.hasCompactSupport.comp_homeomorph (.mulRight x),
    fun h => off (by simpa using (tsupport_comp_eq_preimage E (.mulRight x)).le h)⟩

theorem integrable_potential (hE : g.IsDivisor E) (off : x ∉ tsupport E) : Integrable (potential T E x) :=
  T.integrable_kernel (isOff_translate hE off)

theorem integrable_green (hE : g.IsDivisor E) (off : x ∉ tsupport E) : Integrable (T.green E x) :=
  (integrable_potential hE off).const_mul _

theorem measurable_integral_kernel (hE : Continuous E) : Measurable fun v => ∫ φ, E φ ∂T.kernel v :=
  (hE.stronglyMeasurable.integral_kernel (κ := ⟨T.kernel, T.measurable_kernel⟩)).measurable

theorem green_left (l : ℝ) (E : Pt K → ℝ) (x : Pt K) (v : T.Place) :
    T.green (Cover.left (.central l) E) (.central l * x) v = exp l * T.green E x v := by
  have e (φ : Pt K) : (Pt.central l)⁻¹ * (φ * (.central l * x)) = φ * x := by ext <;> simp; ring
  simp only [Sites.green, Cover.left, e, Pt.frequency_mul, Pt.frequency_central, mul_assoc]

theorem exists_u_bounds (h : IsCompact Z) : ∃ a b, ∀ z ∈ Z, z.u ∈ Icc a b :=
  let ⟨c, le⟩ := h.exists_bound_of_continuousOn TowerGroup.continuous_u.continuousOn
  ⟨-c, c, fun z hz => abs_le.1 (le z hz)⟩

theorem notMem_of_far (far : ∀ w ∈ tsupport E, 2 * ρ ≤ g.dist x w) {y : Pt K} (hy : g.dist x y < ρ) : y ∉ tsupport E :=
  fun h => by linarith [far y h, g.dist_nonneg x y]

variable (T) in
theorem exists_modulus (hE : g.IsDivisor E) (pos : 0 < ρ) (far : ∀ w ∈ tsupport E, 2 * ρ ≤ g.dist x w) :
    ∃ b : T.Place → ℝ, Integrable b ∧ Measurable b ∧ ∀ y z, g.dist x y < ρ → g.dist x z < ρ → ∀ v,
      |potential T E y v - potential T E z v| ≤ g.dist y z * b v := by
  obtain ⟨A, lip, A0⟩ := ((eventually_isLip hE).and (eventually_ge_atTop 0)).exists
  obtain ⟨a, b, bounds⟩ := exists_u_bounds hE.hasCompactSupport
  obtain ⟨f, hf, -, above, near⟩ := exists_bump g (Z := {φ | ∃ y, g.dist x y < ρ ∧ φ * y ∈ tsupport E})
    (a := a - x.u - ρ) (b := b - x.u + ρ) (fun φ ⟨y, hy, mem⟩ => by
      have h₁ := bounds _ mem
      have h₂ := Gauge.u_mem_of_dist_le hy.le
      simp only [mem_Icc, Pt.mul_u] at h₁ h₂
      constructor <;> linarith) pos A0
  have off : IsOff f := ⟨hf.nonneg, hf.continuous, hf.hasCompactSupport, fun one => by
    obtain ⟨φ, ⟨y, hy, mem⟩, lt⟩ := near 1 one
    rw [g.dist_comm, ← g.dist_mul_right _ _ y, one_mul] at lt
    linarith [far _ mem, g.dist_triangle x y (φ * y)]⟩
  refine ⟨_, T.integrable_kernel off, measurable_integral_kernel hf.continuous, fun y z hy hz v => ?_⟩
  have k := T.isLocalKernel v
  rw [potential, potential, ← integral_sub (k.integrable_of_isOff (isOff_translate hE (notMem_of_far far hy)))
    (k.integrable_of_isOff (isOff_translate hE (notMem_of_far far hz))), ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((k.integrable_of_isOff off).const_mul _) (.of_forall fun φ => ?_)
  by_cases! h : ∃ y, g.dist x y < ρ ∧ φ * y ∈ tsupport E
  · refine (lip.lipschitz _ _).trans ?_
    rw [g.dist_mul_left, mul_comm]
    exact mul_le_mul_of_nonneg_left (above φ h) (g.dist_nonneg ..)
  · rw [image_eq_zero_of_notMem_tsupport (h y hy), image_eq_zero_of_notMem_tsupport (h z hz), sub_zero, norm_zero]
    exact mul_nonneg (g.dist_nonneg ..) (hf.nonneg φ)

theorem integrable_mul_green (hD : g.IsDivisor D) (hE : g.IsDivisor E) (pos : 0 < ρ)
    (far : ∀ w ∈ tsupport E, 2 * ρ ≤ g.dist x w) (near : ∀ y ∈ tsupport D, g.dist x y < ρ) (𝒱 : Set T.Place) :
    Integrable fun y => D y * ∫ v in 𝒱, T.green E y v := by
  obtain ⟨b, hb, -, modulus⟩ := exists_modulus T hE pos far
  rw [← integrableOn_iff_integrable_of_support_subset ((Function.support_mul_subset_left ..).trans (subset_tsupport D))]
  simp only [green_eq, integral_const_mul]
  refine (hD.continuous.continuousOn.mul (TowerGroup.continuous_frequency₂.continuousOn.mul fun z hz => ?_)).integrableOn_compact
    hD.hasCompactSupport
  refine tendsto_sub_nhds_zero_iff.1 (squeeze_zero_norm' (a := fun y => g.dist y z * ∫ v in 𝒱, b v)
    (eventually_nhdsWithin_of_forall fun y hy => ?_) (tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))))
  rw [← integral_sub (integrable_potential hE (notMem_of_far far (near y hy))).restrict
    (integrable_potential hE (notMem_of_far far (near z hz))).restrict, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (hb.restrict.const_mul _) (.of_forall (modulus y z (near y hy) (near z hz)))

namespace Source

variable (P : Source g B Ψ s r)

theorem far_piece (far : ∀ z ∈ B, r + a ≤ g.dist x z) {l : ℕ} (hl : l < P.length) :
    ∀ w ∈ tsupport (P.piece l), a ≤ g.dist x w := fun w hw => by
  linarith [far _ (P.mem l hl), P.near l hl w hw, g.dist_triangle x w (P.centre l), g.dist_comm w (P.centre l)]

theorem far_total (far : ∀ z ∈ B, r + a ≤ g.dist x z) : ∀ w ∈ tsupport P.total, a ≤ g.dist x w := fun w hw =>
  (P.exists_piece hw).elim fun _ h => P.far_piece far h.1 w h.2

theorem le_sum_integral (hD : g.IsDivisor D) (pos : 0 < ρ) (far : ∀ z ∈ B, r + 2 * ρ ≤ g.dist x z)
    (near : ∀ y ∈ tsupport D, g.dist x y < ρ) {𝒱 : Set T.Place} (band : IsBand 𝒱)
    (le : ∀ y ∈ tsupport D, ∀ v ∈ 𝒱, a ≤ T.green P.total y v) :
    (∫ y, D y) * (a * volume.real 𝒱) ≤ ∑ l ∈ Finset.range P.length, ∫ y, D y * ∫ v in 𝒱, T.green (P.piece l) y v := by
  have div l (hl : l ∈ Finset.range P.length) := P.isDivisor l (Finset.mem_range.1 hl)
  have each l hl := integrable_mul_green hD (div l hl) pos (P.far_piece far (Finset.mem_range.1 hl)) near 𝒱
  rw [← integral_finsetSum _ each, ← integral_mul_const]
  refine integral_mono (hD.integrable.mul_const _) (integrable_finsetSum _ each) fun y => ?_
  by_cases hy : y ∈ tsupport D
  swap
  · simp [image_eq_zero_of_notMem_tsupport hy]
  have off l (hl : l ∈ Finset.range P.length) := notMem_of_far (P.far_piece far (Finset.mem_range.1 hl)) (near y hy)
  have int l hl := (integrable_green (T := T) (div l hl) (off l hl)).restrict (s := 𝒱)
  dsimp only
  rw [← Finset.mul_sum, ← integral_finsetSum _ int]
  refine mul_le_mul_of_nonneg_left (setIntegral_ge_of_const_le_real band.measurable band.ne_top
    (fun v hv => (le y hy v hv).trans_eq ?_) (integrable_finsetSum _ int)) (hD.nonneg y)
  simp only [Sites.green, sum, Finset.sum_apply]
  rw [integral_finsetSum _ fun l hl => (T.isLocalKernel v).integrable_of_isOff (isOff_translate (div l hl) (off l hl)),
    Finset.mul_sum]

theorem exists_shift (l : ℝ) :
    ∃ Q : Source g ((Pt.central l * ·) '' B) Ψ s r, Q.total = Cover.left (.central l) P.total := by
  refine ⟨⟨P.length, fun i => Cover.left (.central l) (P.piece i), fun i => .central l * P.centre i, P.nonneg,
    fun i hi => isDivisor_left (P.isDivisor i hi) _, fun i hi _ => P.le i hi _, fun i hi w hw => ?_,
    fun i hi => mem_image_of_mem _ (P.mem i hi), P.one_notMem, fun i hi j hj w hw w' hw' => ?_⟩, ?_⟩
  · rw [← g.dist_mul_left _ _ (Pt.central l)⁻¹, inv_mul_cancel_left]
    exact P.near i hi _ (mem_tsupport_left.1 hw)
  · convert P.apart i hi j hj _ (mem_tsupport_left.1 hw) _ (mem_tsupport_left.1 hw') using 1
    ext <;> simp; ring
  · ext; simp [sum, Cover.left]

end Source

variable (g) in
theorem exists_sources (bounded : ∀ z ∈ Z, z.u ∈ Icc a b) (pos : 0 < r) (nonneg : 0 ≤ s) :
    ∃ (Ψ : ℕ → Set (Pt K)) (P : ∀ m, Source g Z (Ψ m) s r), (∀ m, IsAway (Ψ m)) ∧ ∀ w ∈ Z, ∀ᶠ m in atTop, s ≤ (P m).total w := by
  obtain ⟨u, sub, net⟩ := exists_net g bounded (half_pos pos)
  obtain ⟨_, _⟩ := exists_wellOrder (Pt K)
  have main (t : ℝ) (t0 : 0 < t) (t1 : t ≤ r / 2) : ∃ Ψ, ∃ P : Source g Z Ψ s r, IsAway Ψ ∧
      ∀ i ∈ u, ∀ w, g.dist i w ≤ r / 2 → (∀ j ∈ u, j < i → r / 2 + 3 * t ≤ g.dist j w) → s ≤ P.total w := by
    choose ξ hξ below above near using fun i => exists_bump g
      (Z := {w | g.dist i w ≤ r / 2 ∧ ∀ j ∈ u, j < i → r / 2 + 3 * t ≤ g.dist j w}) (fun _ h => Gauge.u_mem_of_dist_le h.1) t0 nonneg
    have close i w (hw : w ∈ tsupport (ξ i)) : g.dist i w < r / 2 + t :=
      (near i w hw).elim fun z h => (g.dist_triangle i z w).trans_lt (add_lt_add_of_le_of_lt h.1.1 h.2)
    have apart {i j} (hj : j ∈ u) (lt : j < i) {w} (hw : w ∈ tsupport (ξ i)) {w'} (hw' : w' ∈ tsupport (ξ j)) : t ≤ g.dist w w' := by
      obtain ⟨z, hz, d⟩ := near i w hw
      linarith [hz.2 j hj lt, close j w' hw', g.dist_triangle j w' z, g.dist_triangle z w w', g.dist_comm z w']
    have away : IsAway ({φ : Pt K | φ.u ∈ Icc (a - b - 2 * r) (b - a + 2 * r)} ∩ {φ | t ≤ g.len φ}) :=
      ⟨(isCompact_u_mem ..).inter_right (isClosed_le continuous_const g.continuous), fun h => t0.not_ge (h.2.trans g.len_one.le)⟩
    obtain ⟨P, total⟩ := exists_source (B := Z) (r := r) (z := fun i => i) u nonneg away.2
      (fun i hi => ⟨hξ i, below i, fun w hw => by linarith [close i w hw], sub hi⟩) fun i hi j hj ne w hw w' hw' => ⟨by
        have h₁ := Gauge.u_mem_of_dist_le (close i w hw).le
        have h₂ := Gauge.u_mem_of_dist_le (close j w' hw').le
        have h₃ := bounded i (sub hi)
        have h₄ := bounded j (sub hj)
        simp only [mem_Icc, mem_setOf_eq, Pt.mul_u, Pt.inv_u] at h₁ h₂ h₃ h₄ ⊢
        constructor <;> linarith,
        (ne.lt_or_gt.elim (fun lt => (apart hi lt hw' hw).trans (g.dist_comm ..).le) (apart hj · hw hw')).trans (g.len_comm ..).le⟩
    exact ⟨_, P, away, fun i hi w h₁ h₂ => (above i w ⟨h₁, h₂⟩).trans
      (total ▸ Finset.single_le_sum (f := ξ) (fun i _ => (hξ i).nonneg) hi w)⟩
  obtain ⟨t, -, mem, lim⟩ := exists_seq_strictAnti_tendsto' (half_pos pos)
  choose Ψ P away fills using fun m => main (t m) (mem m).1 (mem m).2.le
  refine ⟨Ψ, P, away, fun w hw => ?_⟩
  obtain ⟨i, hi, least⟩ := wellFounded_lt.has_min {i | i ∈ u ∧ g.dist i w ≤ r / 2} ((net w hw).imp fun _ h => ⟨h.1, h.2.le⟩)
  refine ((eventually_all_finset u).2 fun j hj => eventually_imp_distrib_left.2 fun lt => ?_).mono fun m => fills m i hi.1 w hi.2
  exact ((lim.const_mul 3).const_add (r / 2)).eventually_le_const (by simpa using not_le.1 fun le => least j ⟨hj, le⟩ lt)

theorem exists_le_integral {X : Type} [MeasurableSpace X] {μ : Measure X} {f : ℕ → X → ℝ} {Z : Set X}
    (hf : ∀ m, Integrable (f m) μ) (nonneg : ∀ m w, 0 ≤ f m w) (pos : 0 < s) (fills : ∀ w ∈ Z, ∀ᶠ m in atTop, s ≤ f m w)
    (lt : .ofReal a < μ Z) : ∃ m, s * a ≤ ∫ w, f m w ∂μ := by
  have mono : Monotone fun m => {w | ∀ k ≥ m, s ≤ f k w} := fun _ _ le _ h k hk => h k (le.trans hk)
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 (lt.trans_le ((measure_mono fun w hw => mem_iUnion.2 (eventually_atTop.1 (fills w hw))).trans
    (mono.measure_iUnion (μ := μ)).le))
  refine ⟨m, le_trans (mul_le_mul_of_nonneg_left ?_ pos.le) (mul_meas_ge_le_integral_of_nonneg (.of_forall (nonneg m)) (hf m) s)⟩
  exact (ENNReal.ofReal_le_iff_le_toReal ((hf m).measure_ge_lt_top pos).ne).1 (hm.le.trans (measure_mono fun w h => h m le_rfl))

end FontaineMazurTheory.Local.Principle
