import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Defs
import Gln.Reciprocity.FontaineMazur.Cover.WeakCurve.Dilation
import Gln.Reciprocity.FontaineMazur.Cover.Divisor.Approximation

noncomputable section

open MeasureTheory Real Set Filter Topology MetricLattice

namespace FontaineMazurTheory.Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {V : Places P law} {E : Bundle Λ} {d : ℝ} {S : (Pt K → ℝ) → E.Sub} {L D D' : Pt K → ℝ} {c : ℝ → ℝ}

namespace IsPrecurve

variable (h : IsPrecurve V d S)
include h

theorem isNeutral : E.IsNeutral := h.isBaseCurve.isNeutral

theorem isSpace : IsSpace E := { h.isNeutral with dim_eq := h.dim_eq }

theorem val_base (hc : Integrable c) (h0 : 0 ≤ c) : d * val (S (base c)) = max (d - Weil.deg c) 0 := h.isBaseCurveOf.val_eq ⟨h0, hc⟩

theorem map_zero : S 0 = ⊤ := by simpa using h.isBaseCurve.map_zero

theorem base_eq_bot (hc : Integrable c) (h0 : 0 ≤ c) (le : d ≤ Weil.deg c) : S (base c) = ⊥ := CompleteMetricLattice.eq_bot_of_val_nonpos (le_of_eq (by simpa [le, h.pos.ne'] using h.val_base hc h0))

theorem anti (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ D') : S D' ≤ S D := by rw [← inf_eq_right, ← h.map_sup hD hD', sup_eq_right.2 le]

theorem add_le_left (hL : IsDivisor L) (hD : IsDivisor D) : S (L + D) ≤ S L := h.anti hL (hL.add hD) (le_add_of_nonneg_right hD.nonneg)

theorem add_le_right (hL : IsDivisor L) (hD : IsDivisor D) : S (L + D) ≤ S D := add_comm L D ▸ h.add_le_left hD hL

theorem relVal_le (hD : IsDivisor D) (hD' : IsDivisor D') :
    d * relVal (S D) (S D') ≤ ∫ x, max (D' x - D x) 0 := by
  rw [relVal, ← h.map_sup hD hD']
  refine (h.val_sub_le hD (hD.sup hD') le_sup_left).trans_eq ?_
  rw [← (hD.sup hD').deg_sub hD]
  simp [deg, ← max_sub_sub_right, max_comm]

theorem relVal_add_le (hL : IsDivisor L) (hD : IsDivisor D) : d * relVal (S L) (S (L + D)) ≤ deg D := by
  simpa [hD.apply_nonneg, deg] using h.relVal_le hL (hL.add hD)

theorem dist_le (hD : IsDivisor D) (hD' : IsDivisor D') : d * dist (S D) (S D') ≤ ∫ x, |D x - D' x| := by
  have a := h.val_sub_le hD (hD.sup hD') le_sup_left
  have b := h.val_sub_le hD' (hD.sup hD') le_sup_right
  rw [dist_eq_val_add_sub, ← h.map_sup hD hD', ← deg_sup_sub_deg_inf hD.2 hD'.2]
  linarith [deg_sup_add_deg_inf hD.2 hD'.2]

theorem dist_le_of_le (hD : IsDivisor D) (hD' : IsDivisor D') (le : D ≤ D') :
    d * dist (S D) (S D') ≤ deg D' - deg D := by
  rw [dist_comm, dist_of_le (h.anti hD hD' le)]; exact h.val_sub_le hD hD' le

theorem dist_left_le (hD : IsDivisor D) (hD' : IsDivisor D') {ε : ℝ} (near : ∫ x, |D x - D' x| ≤ d * ε) (x : Pt K) :
    dist (S (left x D)) (S (left x D')) ≤ ε :=
  le_of_mul_le_mul_left ((h.dist_le (hD.left x) (hD'.left x)).trans ((deg_left x |D - D'|).trans_le near)) h.pos

theorem dist_left_smul_le (hD : IsDivisor D) (hD' : IsDivisor D') {t ε : ℝ} (near : ∫ x, |D x - D' x| ≤ d * ε)
    (ht : 0 ≤ t) (x : Pt K) : dist (S (left x (t • D))) (S (left x (t • D'))) ≤ t * ε := by
  refine h.dist_left_le (hD.smul ht) (hD'.smul ht) ?_ x
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_of_nonneg ht, integral_const_mul]
  grw [near, mul_left_comm]

theorem congr_ae (hD : IsDivisor D) (hD' : IsDivisor D') (eq : D =ᵐ[volume] D') : S D = S D' := by
  refine dist_le_zero.1 (nonpos_of_mul_nonpos_right ((h.dist_le hD hD').trans_eq ?_) h.pos)
  exact integral_eq_zero_of_ae (eq.mono fun x e => by simp [e])

theorem tendsto {ι : Type*} {l : Filter ι} {F : ι → Pt K → ℝ} (hF : ∀ᶠ i in l, IsDivisor (F i)) (hD : IsDivisor D)
    (lim : Tendsto (fun i => ∫ x, |F i x - D x|) l (𝓝 0)) : Tendsto (fun i => S (F i)) l (𝓝 (S D)) := tendsto_iff_dist_tendsto_zero.2 <| squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (hF.mono fun _ hF => (le_div_iff₀' h.pos).2 (h.dist_le hF hD)) (by simpa using lim.div_const d)

theorem continuous_left (hL : IsDivisor L) (hD : IsDivisor D) : Continuous fun x => S (L + left x D) := by
  refine continuous_iff_continuousAt.2 fun x => Metric.nhds_basis_closedBall.tendsto_right_iff.2 fun ε pos => ?_
  obtain ⟨r, hr, near⟩ := exists_integral_left_le hD.2 (mul_pos h.pos pos)
  filter_upwards [Metric.closedBall_mem_nhds x hr] with y hy
  exact le_of_mul_le_mul_left ((h.dist_le (hL.add (hD.left y)) (hL.add (hD.left x))).trans
    (by simpa using near y x hy)) h.pos

theorem le_val (hD : IsDivisor D) : d - deg D ≤ d * val (S D) := by
  have := h.val_sub_le .zero hD hD.nonneg
  rw [h.map_zero, Bundle.val_top, h.dim_eq, deg_zero] at this
  linarith

theorem val_of_admissible (hD : IsDivisor D) (adm : Admissible d D) : d * val (S D) = d - deg D := by
  obtain ⟨c, hc, le, lt⟩ := adm.exists_divisor hD.nonneg
  have := h.val_sub_le hD hc.base le
  rw [mul_sub, h.val_base hc.2 hc.1, max_eq_left (sub_nonneg.2 lt.le), deg_base] at this
  linarith [h.le_val hD]

theorem relVal_add_of_admissible (hL : IsDivisor L) (hD : IsDivisor D) (adm : Admissible d (L + D)) :
    d * relVal (S L) (S (L + D)) = deg D := by
  rw [relVal_of_ge (h.add_le_left hL hD), mul_sub, h.val_of_admissible (hL.add hD) adm,
    h.val_of_admissible hL (adm.of_add_left hD.nonneg), hL.deg_add hD]
  ring

theorem map_inf_of_admissible (hD : IsDivisor D) (hD' : IsDivisor D') (adm : Admissible d (D ⊔ D')) :
    S (D ⊓ D') = S D ⊔ S D' := by
  have i := hD.inf hD'
  refine (eq_of_le_of_val_le (sup_le (h.anti i hD inf_le_left) (h.anti i hD' inf_le_right))
    (le_of_mul_le_mul_left ?_ h.pos)).symm
  have := val_sup_add_val_inf (S D) (S D')
  rw [← h.map_sup hD hD'] at this
  linear_combination h.val_of_admissible i (adm.mono inf_le_sup) + h.val_of_admissible (hD.sup hD') adm +
    h.le_val hD + h.le_val hD' - deg_sup_add_deg_inf hD.2 hD'.2 - d * this

theorem dist_of_admissible (hD : IsDivisor D) (hD' : IsDivisor D') (adm : Admissible d (D ⊔ D')) :
    d * dist (S D) (S D') = ∫ x, |D x - D' x| := by
  rw [MetricLattice.dist_eq, ← h.map_sup hD hD', ← h.map_inf_of_admissible hD hD' adm, ← deg_sup_sub_deg_inf hD.2 hD'.2]
  linear_combination h.val_of_admissible (hD.inf hD') (adm.mono inf_le_sup) - h.val_of_admissible (hD.sup hD') adm

theorem map_add (hD : IsDivisor D) (hD' : IsDivisor D') (apart : ∀ x, D x = 0 ∨ D' x = 0) :
    S (D + D') = S D ⊓ S D' := by
  rw [← h.map_sup hD hD']
  congr 1; ext x
  rcases apart x with e | e <;> simp [e, hD.apply_nonneg, hD'.apply_nonneg]

theorem map_add_add (hL : IsDivisor L) (hD : IsDivisor D) (hD' : IsDivisor D') (apart : ∀ x, D x = 0 ∨ D' x = 0) :
    S (L + D + D') = S (L + D) ⊓ S (L + D') := by
  rw [← h.map_sup (hL.add hD) (hL.add hD')]
  congr 1; ext x
  rcases apart x with e | e <;> simp [e, hD.apply_nonneg, hD'.apply_nonneg]

theorem map_sum {ι : Type*} {s : Finset ι} {F : ι → Pt K → ℝ} (hF : ∀ i ∈ s, IsDivisor (F i))
    (apart : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x, F i x = 0 ∨ F j x = 0) :
    S (∑ i ∈ s, F i) = s.inf fun i => S (F i) := by
  induction s using Finset.cons_induction with
  | empty => exact h.map_zero
  | cons i s hi ih =>
    simp only [Finset.forall_mem_cons] at hF apart
    rw [Finset.sum_cons, Finset.inf_cons, ← ih hF.2 fun j hj => (apart.2 j hj).2]
    refine h.map_add hF.1 (.sum hF.2) fun x => or_iff_not_imp_left.2 fun ne => ?_
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun j hj => (apart.1.2 j hj (fun e => hi (e ▸ hj)) x).resolve_left ne

end IsPrecurve

end FontaineMazurTheory.Cover
