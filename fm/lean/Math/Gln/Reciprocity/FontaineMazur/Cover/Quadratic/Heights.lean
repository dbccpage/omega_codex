import Gln.Reciprocity.FontaineMazur.Cover.Quadratic.Intersection
import Gln.Reciprocity.FontaineMazur.Cover.Square.Dimension
import Gln.Reciprocity.FontaineMazur.Cover.FarFibre.Sections

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {G : Ground Λ} {D : Pt K → ℝ}

namespace HasBoundedSlopes

variable (bounded : HasBoundedSlopes G V) (weak : HasWeakCurve G V)
include bounded weak

theorem halfSquare_le (R : ℝ) : ∃ C > 0, ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V d S →
    ∀ {u τ D}, 0 < τ → IsSmall u R τ D → C * τ < d → halfSquare d S D ≤ intersection G V D D / 2 := by
  have polar := bounded.isPolar weak
  obtain ⟨C, pos, cross⟩ := bounded.crossTerm_eq weak (R + 1)
  obtain ⟨C₀, ctl⟩ := (bounded.eventually_controls (R + 1)).exists
  refine ⟨2 * C, by positivity, fun {E d S} hS u τ D hτ hD lt => le_of_forall_pos_lt_add fun η hη => ?_⟩
  obtain ⟨ε, hε, small⟩ := exists_pos_mul_lt hη (deg D)
  obtain ⟨C₁, -, bound⟩ := polar.bound u (R + 1)
  obtain ⟨θ, hθ, tiny⟩ := exists_pos_mul_lt hε C₁
  suffices halfSquare d S D ≤ intersection G V D D / 2 + ε * deg D by linarith
  refine hD.toIsTestDivisor.thin_induction (p := fun D => halfSquare d S D ≤ intersection G V D D / 2 + ε * deg D) hτ ?_ ?_
  · have : intersection G V 0 0 = 0 := by simpa using polar.smul_left .zero .zero le_rfl
    simp [this, hS.halfSquare_zero]
  filter_upwards [thin_deg_pos, thin_isSmall one_pos hθ, thin_isSmall one_pos (add_pos hτ hτ),
    ctl.eventually_probe_base_le_pairing (c := 0) (u := u) hS (.zero le_rfl) (by simpa using hS.pos) (half_pos hε)]
    with ψ dpos s₁ s₂ h₁ test L x hL le hx ⟨t, ht, size⟩ ih
  have near := hD.livesNear x hx.ne'
  replace s₁ := (s₁ test.1).left_of_near near
  replace h₁ := h₁ test.1 x near
  rw [probe, base_zero, zero_add, hS.halfSquare_zero, Weil.pairing_zero, div_le_iff₀ dpos] at h₁
  have sL : IsSmall u (R + 1) (τ + τ) L := ⟨hL, (hD.livesNear.of_le hL.nonneg
    ((le_add_of_nonneg_right s₁.nonneg).trans le)).mono (by linarith),
    by simpa using size.add (hD.smul_of_le_one ht.1 ht.2).normLE⟩
  have h₂ := cross hS (add_pos hτ hτ) sL ((s₂ test.1).left_of_near near) (by linarith)
  have h₃ := (abs_le.1 (bound hθ (test.left x) s₁.livesNear s₁)).1
  rw [crossTerm] at h₂
  rw [deg_left] at h₃
  rw [polar.add_self hL (test.left x), hL.deg_add (test.left x), deg_left]
  linear_combination ih + h₁ + h₂ + h₃ / 2 + deg ψ / 2 * tiny.le

theorem halfSquare_eq (R : ℝ) : ∃ C > 0, ∀ {E : Bundle Λ} {d} {S : (Pt K → ℝ) → E.Sub}, IsWeakCurveIn G V d S →
    ∀ {u τ D}, 0 < τ → IsSmall u R τ D → C * τ < d → halfSquare d S D = intersection G V D D / 2 := by
  have polar := bounded.isPolar weak
  obtain ⟨b, -, -, -, -, A, hA, plateau⟩ := exists_base_plateau (K := K) R
  obtain ⟨C₁, -, cross⟩ := bounded.crossTerm_eq weak (R + 1)
  obtain ⟨C₂, -, upper⟩ := bounded.halfSquare_le weak (R + 1)
  obtain ⟨C, ctl, le₁, le₂⟩ := ((bounded.eventually_controls (R + 1)).and
    ((eventually_ge_atTop C₁).and (eventually_ge_atTop C₂))).exists
  have := ctl.pos
  refine ⟨C * (A + 1), by positivity, fun {E d S} hS u τ D hτ hD lt => ?_⟩
  have hc := (plateau u).1.smul hτ.le
  have le := (plateau u).2 hD.livesNear hD.normLE
  rw [← base_smul] at hc le
  generalize τ • translate u b = c at hc le
  have rest := hc.sub (hD.mono (by linarith) le_rfl) le
  have pos : 0 < τ * A + τ := by positivity
  replace hD : IsSmall u (R + 1) (τ * A + τ) D := hD.mono (by linarith) (by nlinarith)
  replace lt : C * (τ * A + τ) < d := by linarith
  have h₁ := cross hS pos rest hD (lt.trans_le' (by gcongr))
  have h₂ := polar.add_self rest.toIsTestDivisor hD.toIsTestDivisor
  rw [crossTerm, sub_add_cancel,
    hS.halfSquare_base hc.toIsTestDivisor (ctl.isControlled hS (hc.mono le_rfl (by linarith)) lt).admissible] at h₁
  rw [sub_add_cancel, polar.map_base hc.toIsTestDivisor hc.toIsTestDivisor,
    show ∫ x : Pt K, Weil.pairing c x.u * base c x = Weil.form c c from deg_base fun v => Weil.pairing c v * c v] at h₂
  linarith [upper hS pos rest (lt.trans_le' (by gcongr)), upper hS pos hD (lt.trans_le' (by gcongr))]

theorem intersection_left_self (hD : IsTestDivisor D) (k : Pt K) :
    intersection G V (left k D) (left k D) = k.freq * intersection G V D D := by
  obtain ⟨R, -, τ, hτ, small⟩ := hD.exists_isSmall
  obtain ⟨C₁, -, eq⟩ := bounded.halfSquare_eq weak R
  obtain ⟨C, ctl⟩ := (bounded.eventually_controls R).exists
  obtain ⟨d, pos, lt₁, lt⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop (C₁ * τ)).and (eventually_gt_atTop (C * τ)))).exists
  obtain ⟨S', hS'⟩ := weak.exists_degree pos
  obtain ⟨X, _, _⟩ := law.exists_along
  have := hS'.isNeutral
  have key : ∀ {u F e} {S : (Pt K → ℝ) → G.Sub}, IsSmall u R τ F → IsWeakCurveIn G V e S → e = C * d * exp u →
      intersection G V F F / 2 = e * (d * val (G.tensor.square S S' F) - (d - deg F)) + d * wt F := by
    rintro u F _ S hF hS rfl
    have lim := hS'.subLim_farSections X hF.isDivisor
    have ctl' : ∀ n, IsControlled d S' (C * d * exp u * X.factor n) (left (X.point n) F) := fun n => by
      simpa only [Pt.central_u, exp_add, exp_log (X.factor_pos n), mul_comm (X.factor n), ← mul_assoc] using
        ctl.isControlled hS' (hF.left (X.point n)) lt
    have ge := Eventually.of_forall (f := (X.filter : Filter ℕ)) fun n => (ctl' n).slopesGE
    have le := Eventually.of_forall (f := (X.filter : Filter ℕ)) fun n => (ctl' n).slopesLE
    simp only [← neg_mul _ (X.factor _)] at ge
    have h₁ := eq hS' hτ hF lt₁
    have h₂ := hS.val_square hS'.toIsWeakCurve G.tensor X hF.isBump (lim.slopesGE_bot ge) (lim.slopesLE_top le)
    rw [halfSquare] at h₁
    rw [(lim.best_of_slopes ge le).deg_eq (a := (S' F).deg) (.of_forall fun n => ?_)] at h₂
    · rw [← hS'.val_of_admissible hF.isDivisor (ctl.isControlled hS' hF lt).admissible]
      linear_combination -h₁ - d * h₂
    · have := eq hS' hτ (hF.left (X.point n)) lt₁
      rw [(bounded.isPolar weak).map_central hF.toIsTestDivisor, halfSquare, wt_left, Pt.frequency_central,
        exp_log (X.factor_pos n)] at this
      exact mul_left_cancel₀ pos.ne' (by linear_combination this - X.factor n * h₁)
  obtain ⟨S, hS⟩ := weak.exists_degree (mul_pos k.frequency_pos₂ (mul_pos ctl.pos pos))
  have h₁ := key (small.left k) hS (by rw [add_zero, mul_comm]; rfl)
  have h₂ := key small (hS.rightTranslate k⁻¹) (by simp [k.frequency_pos₂.ne'])
  rw [inv_inv, Tensor.square, square_right (S := fun D => G.tensor.left (S D)), Pt.frequency_inv,
    inv_mul_cancel_left₀ k.frequency_pos₂.ne'] at h₂
  rw [Tensor.square, deg_left, wt_left] at h₁
  linear_combination 2 * h₁ - 2 * k.freq * h₂

theorem exists_form : ∃ Q : Form K, HasHeights G V Q := by
  have polar := bounded.isPolar weak
  obtain ⟨Q, hQ⟩ := polar.exists_form fun hΨ hD k => by
    have := bounded.intersection_left_self weak (hΨ.add hD) k
    rw [left_add, polar.add_self (hΨ.left k) (hD.left k), polar.add_self hΨ hD, bounded.intersection_left_self weak hΨ,
      bounded.intersection_left_self weak hD] at this
    linarith
  refine ⟨Q, fun R => ?_⟩
  obtain ⟨C, pos, eq⟩ := bounded.halfSquare_eq weak R
  refine ⟨C, pos, fun hS _ _ D hτ hD lt => ?_⟩
  rw [hQ D D hD.toIsTestDivisor hD.toIsTestDivisor, ← eq hS hτ hD lt, halfSquare]
  ring

end HasBoundedSlopes

end FontaineMazurTheory.Cover
