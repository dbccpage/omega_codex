import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Norm

noncomputable section

open MeasureTheory Real Set Filter Topology
open scoped ContDiff

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {D : Pt K → ℝ} {d r ε : ℝ} {p : (Pt K → ℝ) → Prop}

theorem thin_isBump : ∀ᶠ ψ in thin K, IsBump ψ :=
  eventually_thin.2 ⟨1, one_pos, fun _ h _ _ => eventually_mem_nhdsWithin.mono fun _ ht => h.smul (le_of_lt ht)⟩
theorem thin_deg_pos : ∀ᶠ ψ in thin K, 0 < deg ψ :=
  eventually_thin.2 ⟨1, one_pos, fun χ _ h _ => eventually_mem_nhdsWithin.mono fun t ht => (deg_smul t χ).symm ▸ mul_pos ht h⟩
theorem thin_le (pos : 0 < ε) : ∀ᶠ ψ in thin K, ∀ x, ψ x ≤ ε := by
  refine eventually_thin.2 ⟨1, one_pos, fun χ h _ _ => ?_⟩
  obtain ⟨C, -, le⟩ := h.exists_le
  exact (eventually_pos_and_mul_lt C pos).mono fun t ht x => (mul_le_mul_of_nonneg_left (le x) ht.1.le).trans ht.2.le
theorem thin_dist_lt (pos : 0 < r) : ∀ᶠ ψ in thin K, ∀ x, ψ x ≠ 0 → dist x 1 < r :=
  eventually_thin.2 ⟨r, pos, fun _ _ _ h => .of_forall fun _ x hx => h x (right_ne_zero_of_mul hx)⟩
theorem thin_livesNear (pos : 0 < r) : ∀ᶠ ψ in thin K, LivesNear 0 r ψ :=
  (thin_dist_lt pos).mono fun _ h x hx => (x.abs_u_sub_le 1).trans (h x hx).le
theorem thin_admissible (pos : 0 < ε) : ∀ᶠ ψ in thin K, Admissible ε ψ := by
  filter_upwards [thin_livesNear one_pos, thin_le (ε := ε / 3) (by positivity)] with ψ near le
  exact near.admissible zero_le_one le (by linarith)
theorem thin_deg_lt (pos : 0 < ε) : ∀ᶠ ψ in thin K, deg ψ < ε := by
  filter_upwards [thin_admissible pos, thin_isBump] with ψ adm h using adm.deg_lt h.integrable
theorem tendsto_deg_thin : Tendsto deg (thin K) (𝓝[>] 0) :=
  (nhdsGT_basis _).tendsto_right_iff.2 fun _ pos => thin_deg_pos.and (thin_deg_lt pos)
theorem thin_abs_integral_sub_le {f : Pt K → ℝ} (hf : Continuous f) {C : Set (Pt K)} (hC : IsCompact C) (pos : 0 < ε) :
    ∀ᶠ ψ in thin K, ∀ x ∈ C, |(∫ y, f y * left x ψ y) - f x * deg ψ| ≤ ε * deg ψ := by
  obtain ⟨r, hr, unif⟩ := Metric.mem_uniformity_dist.1
    (hC.uniformContinuousAt_of_continuousAt f (fun _ _ => hf.continuousAt) (Metric.dist_mem_uniformity pos))
  filter_upwards [thin_dist_lt hr, thin_isBump] with ψ near h x hx
  have close (y) (hy : 0 < left x ψ y) : |f x - f y| < ε := unif (by simpa [dist_comm x] using near _ hy.ne') hx
  have b := h.left x
  have up := b.isDivisor.integral_mul_le (a := f x + ε) (b.integrable_mul hf) fun y hy => by linarith [abs_lt.1 (close y hy)]
  have low := b.isDivisor.le_integral_mul (a := f x - ε) (b.integrable_mul hf) fun y hy => by linarith [abs_lt.1 (close y hy)]
  rw [deg_left] at up low
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem thin_abs_wt_sub_le (pos : 0 < ε) : ∀ᶠ ψ in thin K, |wt ψ - deg ψ| ≤ ε * deg ψ := by
  simpa [wt] using thin_abs_integral_sub_le Pt.continuous_frequency (isCompact_singleton (x := (1 : Pt K))) pos
theorem tendsto_wt_div_deg_thin : Tendsto (fun ψ => wt ψ / deg ψ) (thin K) (𝓝 1) := by
  refine Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_
  filter_upwards [thin_abs_wt_sub_le pos, thin_deg_pos] with ψ le h
  rwa [Metric.mem_closedBall, Real.dist_eq, div_sub_one h.ne', abs_div, abs_of_pos h, div_le_iff₀ h]
theorem Admissible.thin_add (h : Admissible d D) : ∀ᶠ ψ in thin K, ∀ x, Admissible d (D + left x ψ) :=
  let ⟨_, pos, room⟩ := h.exists_room
  (thin_admissible pos).mono fun _ adm x => by simpa using room.add (adm.left x)
theorem thin_isSmall (hr : 0 < r) (pos : 0 < ε) : ∀ᶠ ψ in thin K, IsTest ψ → IsSmall 0 r ε ψ := by
  have bound : ∀ᶠ ψ in thin K, IsTest ψ → NormLE ε ψ := by
    refine eventually_thin.2 ⟨1, one_pos, fun χ _ _ _ => ?_⟩
    filter_upwards [eventually_imp_distrib_left.2 fun h : IsTest χ => h.eventually_normLE_smul pos, self_mem_nhdsWithin]
      with t le (ht : 0 < t) test
    exact le (by simpa [ht.ne'] using test.smul t⁻¹)
  filter_upwards [bound, thin_isBump, thin_livesNear hr] with ψ le h near test using ⟨⟨test, h.1⟩, near, le test⟩
theorem frequently_thin_isTestDivisor : ∃ᶠ ψ in thin K, IsTestDivisor ψ := by
  intro none
  obtain ⟨r, pos, none⟩ := eventually_thin.1 none
  obtain ⟨χ, h, -, one, near⟩ := exists_plateau_ball (1 : Pt K) pos
  obtain ⟨t, no, ht⟩ := ((none χ h.isBump (h.isBump.deg_pos (x := 1) (by simp [one 1])) near).and eventually_mem_nhdsWithin).exists
  exact no (h.smul (le_of_lt ht))

instance : (thin K).NeBot := frequently_true_iff_neBot _ |>.1 (frequently_thin_isTestDivisor.mono fun _ _ => trivial)

theorem tendsto_thin_of_homogeneous {f : (Pt K → ℝ) → Pt K → ℝ} (smul : ∀ (t : ℝ) χ, f (t • χ) = t • f χ)
    (bump : ∀ χ, IsBump χ → IsBump (f χ)) (e : Pt K ≃ Pt K) (dist_eq : ∀ x, dist (e x) 1 = dist x 1)
    (zero : ∀ χ x, f χ x = 0 ↔ χ (e x) = 0) : Tendsto f (thin K) (thin K) := by
  refine tendsto_iff_eventually.2 fun p hp => ?_
  obtain ⟨r, pos, hp⟩ := eventually_thin.1 hp
  refine eventually_thin.2 ⟨r, pos, fun χ h deg_pos near => ?_⟩
  obtain ⟨x, hx⟩ := exists_ne_zero_of_integral_ne_zero deg_pos.ne'
  simpa only [smul] using hp _ (bump χ h) ((bump χ h).deg_pos (x := e.symm x) (by simpa [zero]))
    fun y hy => dist_eq y ▸ near _ (mt (zero χ y).2 hy)

theorem tendsto_smul_thin {a : ℝ} (pos : 0 < a) : Tendsto (a • ·) (thin K) (thin K) :=
  tendsto_thin_of_homogeneous (fun _ _ => smul_comm ..) (fun _ h => h.smul pos.le) (.refl _) (by simp) (by simp [pos.ne'])
theorem tendsto_reflect_thin : Tendsto reflect (thin K) (thin K) :=
  tendsto_thin_of_homogeneous (fun _ _ => reflect_smul _ _) (fun _ h => h.reflect) (.inv _) (by simp)
    fun _ x => by simp [x.frequency_pos₂.ne']
theorem tendsto_left_right_thin (k : Pt K) : Tendsto (fun ψ => left k (right k ψ)) (thin K) (thin K) :=
  tendsto_thin_of_homogeneous (fun _ _ => by rw [right_smul, left_smul]) (fun _ h => (h.right k).left k)
    ((Equiv.mulLeft k⁻¹).trans (.mulRight k)) (fun x => by simpa [mul_assoc] using dist_mul_right x 1 k)
    (by simp [k.frequency_pos₂.ne'])

theorem thin_forall_smul (h : ∀ᶠ ψ in thin K, p ψ) : ∀ᶠ ψ in thin K, ∀ a ∈ Ioc (0 : ℝ) 1, p (a • ψ) := by
  obtain ⟨r, pos, h⟩ := eventually_thin.1 h
  refine eventually_thin.2 ⟨r, pos, fun χ a b c => ?_⟩
  obtain ⟨t₀, pos, all⟩ := (nhdsGT_basis _).eventually_iff.1 (h χ a b c)
  filter_upwards [Ioo_mem_nhdsGT pos] with t ht a ha
  rw [smul_smul]
  exact all ⟨mul_pos ha.1 ht.1, (mul_le_of_le_one_left ht.1.le ha.2).trans_lt ht.2⟩

theorem exists_radius_of_thin (h : ∀ᶠ ψ in thin K, p ψ) : ∃ r > 0, ∀ F x, IsBump F → 0 < F x →
    (∀ y, F y ≠ 0 → dist y x < r) → ∀ᶠ s : ℝ in 𝓝[>] 0, p (left x⁻¹ (s • F)) :=
  let ⟨r, pos, h⟩ := eventually_thin.1 h
  ⟨r, pos, fun F x hF hx near =>
    h (left x⁻¹ F) (hF.left x⁻¹) (by simpa using hF.deg_pos hx.ne') fun y hy => by simpa using near _ hy⟩

end FontaineMazurTheory.Cover
