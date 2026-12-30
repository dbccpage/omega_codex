import Gln.Reciprocity.FontaineMazur.Cover.Square.Dimension
import Gln.Reciprocity.FontaineMazur.Cover.Product.DivisionCofactor
import Gln.Reciprocity.FontaineMazur.Cover.Divisor

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E E' T : Bundle Λ} {d d' ε : ℝ} {S : (Pt K → ℝ) → E.Sub} {S' : (Pt K → ℝ) → E'.Sub}
  {G : Ground Λ} {L D : Pt K → ℝ} {b : ℝ → ℝ}

theorem IsWeakCurve.val_eq_div (h : IsWeakCurve V d S) (hD : IsDivisor D) (le : deg D ≤ d) :
    val (S D) = (d - deg D) / d := by
  rw [eq_div_iff h.pos.ne', mul_comm, h.val_eq hD, max_eq_left (sub_nonneg.2 le)]

theorem IsWeakCurve.disjoint_square {F : Pt K → ℝ} (h : IsWeakCurve V d S) (h' : IsWeakCurve V d' S') (t : Tensor E E' T)
    (hF : IsBump F) (hD : IsDivisor D) (le : d' ≤ deg D + deg F) : Disjoint (t.square S S' F) (t.right (S' D)) := by
  have := h.val_square_inf_le h' t hF .zero hD
  rw [max_eq_right (a := d' - _ - _) (by linarith), mul_zero, h.map_zero, TopHomClass.map_top, top_inf_eq] at this
  exact disjoint_iff.2 (CompleteMetricLattice.eq_bot_of_val_nonpos (nonpos_of_mul_nonpos_right this (mul_pos h.pos h'.pos)))

namespace HasBoundedSlopes

variable (bounded : HasBoundedSlopes G V) (h : IsWeakCurve V d S) (h' : IsWeakCurveIn G V d' S') (t : Tensor E E' T)
include bounded h h'

theorem eventually_isDiagonal_square (X : Scales ℕ) [X.IsFar] [law.Along X] (pos : 0 < ε) : ∀ᶠ Δ in thin K, IsTest Δ →
    (t.square S S' Δ).DegGE 0 ∧ X.IsDiagonal d S d' S' t ε Δ (t.square S S' Δ) := by
  have hd := h.pos
  have hd' := h'.pos
  obtain ⟨C, hC, bound⟩ := bounded 1
  obtain ⟨τ, hτ, lt⟩ := exists_pos_mul_lt (lt_min hd hd') C
  rw [lt_min_iff] at lt
  obtain ⟨η, small, hη : 0 < η⟩ := ((((show Continuous fun η : ℝ => (d' + η) * (1 + η) + (C * d' + d) * η by fun_prop).tendsto
    0).eventually_le_const (u := d' + ε) (by simpa)).filter_mono nhdsWithin_le_nhds |>.and
      (eventually_mem_nhdsWithin (s := Ioi 0))).exists
  filter_upwards [thin_isBump, thin_deg_pos, thin_deg_lt hd', thin_isSmall one_pos hτ,
    h'.eventually_exists_isFibre X hη] with Δ hΔ posΔ ltΔ isSmall ⟨Y, hY⟩ test
  have slopes (u : ℝ) := bound h' hτ ((isSmall test).left (.central u)) lt.2
  simp only [Pt.central_u, add_zero] at slopes
  have lim := h'.subLim_farSections X hΔ.isDivisor
  have ge := (lim.slopesGE_bot (a := -(C * τ)) (.of_forall fun n => (slopes _).1.mono
    (by rw [exp_log (X.factor_pos n), neg_mul]))).mono (neg_le_neg lt.1.le)
  have le := lim.slopesLE_top (a := C * d') (.of_forall fun n => (slopes _).2.mono (by rw [exp_log (X.factor_pos n)]))
  have neutral := h.degGE_square h'.1 t X hΔ ge (H := C * τ) fun u => (slopes u).1.degGE.mono (by
    rw [neg_mul, neg_le_neg_iff]
    exact mul_le_of_le_one_right (by positivity) ((val_mono le_top).trans h'.dim_eq.le))
  have hζ : 0 < deg Δ / d' := by positivity
  refine ⟨neutral, ?_, ⟨_, (dist_self _).trans_le (by positivity), (h.farRank_square h'.1 t X hΔ).trans_le (by positivity)⟩,
    neutral.mono (neg_nonpos.2 (by positivity))⟩
  have h₁ := deg_le_add_slopeExcess Bundle.Sub.deg (-d) (C * d') ge.finLE le.finLE hY.slopesLE.finDeg_left bot_le le_top
  have h₂ := hY.slopesLE.deg_le
  rw [le.slopeExcess_eq, ge.slopeDeficit_eq] at h₁
  rw [Bundle.IsNeutral.deg_top, Bundle.val_top, X.dim_farBundle, h'.dim_eq] at h₂
  rw [mul_sub, h.val_square_of_slopesGE h'.1 t X hΔ ge, h'.val_eq_div hΔ.isDivisor ltΔ.le, sub_div, div_self hd'.ne']
  have near := (dist_eq_relVal_add_relVal ..).symm.trans_le hY.dist_le
  linarith [mul_le_mul_of_nonneg_right small hζ.le,
    mul_le_mul_of_nonneg_left (le_of_abs_le hY.abs_codim_sub_le) (add_pos hd' hη).le,
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (relVal_nonneg ..)).trans near) (mul_pos hC hd').le,
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (relVal_nonneg ..)).trans near) hd.le]

theorem eventually_dist_square_sup_le (hb : BaseCurve.IsDivisor b) (one : Weil.deg b = 1) (hL : IsDivisor L)
    (hD : IsDivisor D) (adm : Admissible (d - d') (L + D)) (lt : deg D < d') (pos : 0 < ε) : ∀ᶠ Δ in thin K, IsTest Δ →
      dist (t.square S S' Δ ⊔ t.left (S (base (d' • b) + L)) ⊓ t.right (S' D))
        (t.square S S' Δ ⊔ t.left (S (L + D)) ⊓ t.right (S' (base ((d' - deg Δ) • b)))) ≤ ε * (deg Δ / d') := by
  obtain ⟨X, _, _⟩ := law.exists_along
  have hd := h.pos
  have hd' := h'.pos
  have room := adm.deg_lt (hL.add hD).integrable
  rw [hL.deg_add hD] at room
  have D0 := hD.deg_nonneg
  have div {r : ℝ} (hr : 0 ≤ r) : IsDivisor (base (r • b) : Pt K → ℝ) := hb.base.smul hr
  have degree (r : ℝ) : deg (base (r • b) : Pt K → ℝ) = r := by rw [base_smul, deg_smul, deg_base, one, mul_one]
  obtain ⟨η, hη, exchange⟩ := Scales.exists_of_eventually_diagonals
    (h.diagonal_exchange h'.1 X t hb one hL hD adm (ε := ε / 3) (by positivity))
  have lim := tendsto_wt_div_deg_thin.mul (((tendsto_deg_thin (K := K)).mono_right nhdsWithin_le_nhds).const_sub (d' - deg D))
  filter_upwards [exchange, bounded.eventually_isDiagonal_square h h' t X hη, thin_isBump, thin_deg_pos,
    thin_deg_lt (sub_pos.2 lt), thin_deg_lt (ε := (d - d' - deg L) / 2) (by linarith), thin_abs_wt_sub_le one_pos,
    lim.eventually_const_le (u := d' - deg D - d * ε / 3) (by linarith [mul_pos hd pos])]
    with Δ exchange diagonal hΔ posΔ lt₁ lt₂ weight lim test
  have exchange := exchange _ (diagonal test).2
  have hA := (div hd'.le).add hL
  have degA : deg (base (d' • b) + L) = d' + deg L := by rw [(div hd'.le).deg_add hL, degree]
  have hZ := div (r := d' - deg Δ) (by linarith)
  have inter := h.val_square_inf_le h'.1 t hΔ hA hD
  rw [degA, max_eq_left (by linarith [le_of_abs_le weight]), max_eq_left (by linarith)] at inter
  rw [div_mul_eq_mul_div, le_div_iff₀ posΔ] at lim
  have v₁ : d * d' * val (t.left (S (base (d' • b) + L)) ⊓ t.right (S' D)) = (d - (d' + deg L)) * (d' - deg D) := by
    rw [t.val_inf, h.val_eq_div hA (by linarith), h'.val_eq_div hD lt.le, degA]; field_simp
  have v₂ : d * d' * val (t.left (S (L + D)) ⊓ t.right (S' (base ((d' - deg Δ) • b)))) = (d - (deg L + deg D)) * deg Δ := by
    rw [t.val_inf, h.val_eq_div (hL.add hD) (by rw [hL.deg_add hD]; linarith), h'.val_eq_div hZ (by rw [degree]; linarith),
      degree, hL.deg_add hD, sub_sub_cancel]
    field_simp
  replace exchange := (relVal_mono (inf_le_inf_right (t.right (S' D)) (t.left_mono (h.anti (hZ.add hL) hA
    (add_le_add (base_mono (smul_le_smul_of_nonneg_right (sub_le_self _ posΔ.le) hb.nonneg)) le_rfl)))) le_rfl).trans exchange
  generalize t.square S S' Δ = U at *
  generalize t.left (S (base (d' • b) + L)) ⊓ t.right (S' D) = N at *
  generalize t.left (S (L + D)) ⊓ t.right (S' (base ((d' - deg Δ) • b))) = W at *
  rw [← relVal_sup_eq_of_le le_sup_right, sup_comm N, sup_comm W] at exchange
  have : val W - val N + val (U ⊓ N) ≤ ε / 3 * (deg Δ / d') := by
    refine le_of_mul_le_mul_left ?_ (mul_pos hd hd')
    rw [show d * d' * (ε / 3 * (deg Δ / d')) = d * ε / 3 * deg Δ by field_simp]
    linarith
  linarith [dist_eq_relVal_add_relVal (U ⊔ N) (U ⊔ W), val_sub_val (U ⊔ N) (U ⊔ W), val_sup_add_val_inf U N,
    CompleteMetricLattice.val_sup_le U W]

end HasBoundedSlopes

end FontaineMazurTheory.Cover
