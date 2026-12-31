import Gln.Reciprocity.FontaineMazur.Cover.Sheet.Defs
import Gln.Reciprocity.FontaineMazur.Cover.Sheet.MarkedSections

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover.Sheet

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E W T : Bundle Λ}

private theorem eventually_mul_le (a : ℝ) {b : ℝ} (pos : 0 < b) : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x ∧ a * x ≤ b :=
  eventually_mem_nhdsWithin.and (nhdsWithin_le_nhds
    (((continuous_const.mul continuous_id).tendsto' 0 0 (mul_zero a)).eventually_le_const pos))

theorem Window.Holds.eventually_holdsEven {w : Window} {F : Pt K → ℝ} (h : w.Holds F) {η : ℝ} (pos : 0 < η) :
    ∀ᶠ σ in 𝓝[>] 0, ∀ u, (w.move u).HoldsEven σ η (left (.central u) F) := by
  obtain ⟨σ₀, pos₀, near⟩ := Metric.uniformContinuous_iff.1 h.uniformContinuous η pos
  filter_upwards [Ioo_mem_nhdsGT pos₀] with σ hσ u
  refine ⟨h.move u, fun v κ κ' le => sub_le_iff_le_add'.1 ((le_abs_self _).trans (near ?_).le)⟩
  simpa [Pt.dist_eq] using le.trans_lt hσ.2

private theorem dominates_move {φ : Pt K} {δ : ℝ} {D D' : Pt K → ℝ} (h : Dominates φ δ D D') (u : ℝ) :
    Dominates φ (δ * exp u) (left (.central u) D) (left (.central u) D') := by
  intro x
  obtain ⟨y, rfl⟩ : ∃ y, x = .central u * y := ⟨_, (mul_inv_cancel_left ..).symm⟩
  rw [← mul_assoc, ← Pt.central_mul_comm, mul_assoc, Pt.frequency_mul, Pt.frequency_mul, Pt.frequency_central,
    ← mul_min_of_nonneg _ _ (exp_pos u).le, mul_comm δ, mul_div_mul_left _ _ (exp_pos u).ne']
  simpa only [left_apply, inv_mul_cancel_left] using h y

theorem fermat_marked (V : Places P law) (t : Tensor E W T) [IsSpace W] {p k : ℕ} {j : ℤ} {δ ε : ℝ} {g : K} {w : Window}
    {L D D' : Pt K → ℝ} (good : law.Good p) (hj : j ≠ 0) (hδ : 0 < δ) (width : w.width = k * log p) (hL : IsBump L)
    (hD : IsBump D) (hD' : IsBump D') (holds : w.Holds (L + D + D')) (dom : Dominates (Pt.frob p g ^ j) δ D D')
    (pos : 0 < ε) : ∀ᶠ ρ in 𝓝[>] 0, ∀ A, MeasurableSet A → A ⊆ Metric.ball g ρ →
    ∀ᶠ r in 𝓝[>] 0, ∀ N : Net K r, ∀ᶠ ε' in 𝓝[>] 0, ∀ h (M : ℝ → K → W.Sub), IsMarks V univ N ε' p h M →
    ∀ q > 0, ∀ᶠ θ in atTop, ∀ d S, IsWeakCurve P.line d S → w.order * w.width < d → ∀ u,
      d * lengthMod ((δ * exp u) • V.above p A)
        ((w.move u).marked (k * q) S t N.points (fun v => M (v + log θ)) (left (.central u) (L + D)))
        ((w.move u).marked (k * q) S t N.points (fun v => M (v + log θ)) (left (.central u) (L + D'))) ≤
      ε * size ((δ * exp u) • V.above p A) := by
  have width_pos := w.width_pos
  have hk : 0 < k := Nat.pos_of_ne_zero fun e => by simp [width, e] at width_pos
  have holdsF := holds.of_le (hL.add hD) (le_add_of_nonneg_right hD'.nonneg)
  have holdsF' := holds.of_le (hL.add hD') (add_le_add (le_add_of_nonneg_right hD.nonneg) le_rfl)
  have holdsD := holdsF.of_le hD (le_add_of_nonneg_left hL.nonneg)
  obtain ⟨η, ⟨-, small⟩, hη⟩ := ((eventually_mul_le (w.width * (5 * w.order + 10)) pos).and (Ioc_mem_nhdsGT one_pos)).exists
  have η0 := hη.1
  obtain ⟨σ, σ0 : 0 < σ, even, even'⟩ := (eventually_mem_nhdsWithin.and
    ((holdsF.eventually_holdsEven η0).and (holdsF'.eventually_holdsEven η0))).exists
  filter_upwards [eventually_mul_le (2 * k) σ0] with ρ ⟨ρ0, hρ⟩ A hA near
  have nonneg := V.above_nonneg p hA
  obtain zero | mass := nonneg.eq_or_lt
  · simp [← zero]
  replace mass := size_pos mass
  filter_upwards [eventually_mul_le (10 * k) σ0, Ioc_mem_nhdsGT σ0] with r ⟨r0, hr⟩ rσ N
  obtain ⟨e, e0, card⟩ := (eventually_mul_le N.points.card η0).exists
  filter_upwards [Ioc_mem_nhdsGT e0, eventually_mul_le (log p) (mul_pos η0 mass),
    eventually_mul_le (k * (N.points.card ^ 2 + N.points.card + 1) * log p) (mul_pos e0 mass)]
    with ε' ⟨ε0, εe⟩ ⟨_, ε₁⟩ ⟨_, ε₂⟩ h M hM q hq
  have period : log p = q * (w.width / (k * q : ℕ)) := by rw [width]; push_cast; field_simp
  choose! C hC using fun m (lt : m < k * q) => w.exists_contact_le P E lt
  have large (c : ℝ) {a : ℝ} (pos : 0 < a) : ∀ᶠ θ in atTop, c ≤ a * θ := (tendsto_id.const_mul_atTop pos).eventually_ge_atTop c
  filter_upwards [eventually_gt_atTop 0, large δ (exp_pos w.start), (Finset.range (k * q)).eventually_all.2 fun m _ =>
    large (C m) (a := η * (w.width / (k * q : ℕ)) * size (V.above p A) * exp w.start) (by positivity)]
    with θ θ0 θδ θC d S hS lt u
  have fits : (w.move u).Fits P (k * q) d S := ⟨hS, by positivity, lt⟩
  have δ0 : 0 < δ * exp u := by positivity
  have ϱ0 : 0 < exp w.start * θ * exp u := by positivity
  refine (fits.lengthMod_marked_le t (ϱ := exp w.start * θ * exp u) period good.1 hq hj δ0 (by gcongr)
    (hL.left _).nonneg (holdsD.move u) (hD'.left _).nonneg (dominates_move dom u) (even u) (even' u) nonneg
    (V.above_le p hA) rσ.2 ⟨η0.le, hη.2⟩ e0.le card ⟨smul_nonneg ϱ0.le nonneg, ?_, ?_⟩ ?_ ?_).trans
    (mul_le_mul_of_nonneg_right small (size_nonneg (smul_nonneg δ0.le nonneg)))
  · intro m lt J hJ hm f hf
    refine (hC m lt u d S fits J hJ hm f hf _ (smul_nonneg ϱ0.le nonneg)).trans ?_
    rw [size_smul, Window.move_width]
    linear_combination exp u * θC m (Finset.mem_range.2 lt)
  · intro m lt β hβ
    have ik : ((m / q : ℕ) : ℝ) ≤ k := mod_cast ((Nat.div_lt_iff_lt_mul hq).2 lt).le
    have shift := Window.point_shift (w := w.move u) period (m := m % q) (m' := m) (j := (m / q : ℕ))
      (mod_cast (Nat.mod_add_div' m q).symm)
    have key := lengthMod_marksNear_pow_le hM good hA ε0.le near ϱ0 (v := (w.move u).point (k * q) (m % q) + log θ) (by
      rw [Window.point_move, exp_add, exp_add, exp_log θ0, mul_right_comm]; gcongr; exact w.start_le_point ..) hβ (m / q)
    rw [shift, Int.cast_natCast, add_right_comm, size_smul]
    refine (lengthMod_mono le_rfl le_rfl (marksNear_le _ ?_)).trans (key.trans ?_)
    · rw [dist_self]; linear_combination (ρ + 5 * r) * ik + hρ / 2 + hr / 2
    · have := mul_le_mul_of_nonneg_right ik (mul_nonneg (Nat.cast_nonneg (N.points.card ^ 2 + N.points.card + 1))
        (mul_nonneg ε0.le (mul_nonneg ϱ0.le (log_natCast_nonneg p))))
      push_cast at this
      linear_combination exp w.start * θ * exp u * ε₂ + this
  · intro v Y ge le
    refine (spansMod_above hM good hA δ0 _ Y ge le).trans ?_
    rw [size_smul]; linear_combination δ * exp u * ε₁
  · exact fun v β hβ => (hM.val_le _ trivial β hβ).trans (add_le_add le_rfl εe)

end FontaineMazurTheory.Cover.Sheet
