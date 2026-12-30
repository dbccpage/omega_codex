import Gln.GaussianModel.SteinbergForms.FilledFibre.Stokes.NefWeights
import Gln.GaussianModel.SteinbergForms.HodgeMetric.Points.BumpFunctions

noncomputable section
namespace SteinbergForms.Filling.Stokes
open Filter Topology Set SteinbergForms.Leaf
open SteinbergRankThree.Datum (ℓ)
open Potential (Slow lg powNeg_neg_log)
open Cover.Points (HasKind edge)
open scoped NNReal MatrixGroups
variable [SteinbergRankThree.Datum] {m j : ℕ} {A : Leaf.Annulus} {Y : Set (Pt (m + 1))} {z : Pt (m + 1)}

theorem slow_period {w} (h : ∀ c > 0, IsPeriod (A.zone 0 (coords m) c) w ∧ Above (A.zone 0 (coords m) c) w) (y : Interior A (coords m) Y) :
    Slow Y fun z => lg (w z) := by
  obtain ⟨V, near, μ, p, b, c, q, sub⟩ := y.around
  replace sub := sub.trans (A.zone_mono p.le le_rfl)
  obtain ⟨h, a⟩ := h c q
  refine .of_near fun η e => ?_
  obtain ⟨v, ⟨k, k0, g⟩, l⟩ := h.exists_rooted (A.steady ..) a e
  have ⟨d, d0, le⟩ := a.mono fun z i => (l z i).1
  have ak : Above (A.zone 0 (coords m) c) (v ^ k) := ⟨_, pow_pos d0 k, fun z i => pow_le_pow_left' (le z i) k⟩
  obtain ⟨u, vert, eq⟩ := g.exists.choose_spec.exists_vertical ak b sub
  refine ⟨_, (slow_log ((Potential.slow_vertical y.bounded vert).congr (mem_of_superset near eq)) (ak.subset ((Potential.subset_of_around near).trans sub))).map
    (continuous_id.div_const (k : ℝ)), mem_of_superset near fun z i => ?_⟩
  have o := a.pos (sub i)
  have x := Potential.log_le_log₂ o (l z (sub i)).1
  have y := Potential.log_le_log₂ (mul_pos (negPower_pos η) (o.trans_le (l z (sub i)).1)) (l z (sub i)).2
  rw [Potential.log_mul₂ (by simp) (o.trans_le (l z (sub i)).1).ne'] at y
  have : lg (v z ^ k) / k = lg (v z) := by simp [lg, Real.logb_pow, k0]
  simp only [mem_ofPred, id, Pi.pow_apply, this, Real.dist_eq, abs_le]
  constructor <;> linarith [Potential.neg_le_log₂ (le_refl (pw η))]

def coord (z : Pt (m + 1)) (k : Fin 2) (i : Fin (m + 1)) : ℂ_[ℓ] := z.form k (algebraMap ℚ_[ℓ] _ ∘ Pi.single i 1)

def term (j : ℕ) (i : Fin (m + 1)) (z : Pt (m + 1)) : ℂ_[ℓ] := coord z 0 i ^ ℓ ^ j * coord z 1 i

def incidence (j : ℕ) (z : Pt (m + 1)) : ℝ≥0 := max ‖∑ i, term j i z‖₊ (pw (ℓ : ℝ)⁻¹ * Finset.univ.sup (‖term j · z‖₊))

theorem norm_term (o : Roots.log z.base ≠ 0) (i) : ‖term j i z‖₊ = z.wall 0 (Pi.single i 1) ^ ℓ ^ j * z.wall 1 (Pi.single i 1) := by
  simp [term, coord, Shtuka.wall_eq o]

theorem wall_le_one (o : Roots.log z.base ≠ 0) (k i) : z.wall k (Pi.single i 1) ≤ 1 := (Finset.le_sup (f := (z.wall k <| Pi.single · 1)) (by simp)).trans (Shtuka.sup_wall o k).le

theorem incidence_le {c} (i) : (incidence j z ≤ c ∧ ∀ k ≠ i, ‖term j k z‖₊ ≤ c) ↔ ∀ k, ‖term j k z‖₊ ≤ c := by
  refine ⟨fun ⟨a, b⟩ k => (ne_or_eq k i).elim (b k) ?_, fun h => ⟨max_le (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun k _ => h k)
    (mul_le_of_le_one_of_le (by simp) (by simpa)), fun k _ => h k⟩⟩
  rintro rfl
  rw [eq_sub_of_add_eq (Fintype.sum_eq_add_sum_compl k (term j · z)).symm, sub_eq_add_neg]
  exact (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (le_sup_left.trans a) ((nnnorm_neg _).trans_le (IsUltrametricDist.nnnorm_sum_le_of_forall_le (by simpa))))

theorem term_le_one (o : Roots.log z.base ≠ 0) (i) : ‖term j i z‖₊ ≤ 1 := by grw [norm_term o, wall_le_one o, wall_le_one o]; simp

theorem le_incidence (j) (z : Pt (m + 1)) : pw (ℓ : ℝ)⁻¹ * ‖term j 0 z‖₊ ≤ incidence j z :=
  le_sup_of_le_right (mul_le_mul_right (Finset.le_sup (f := (‖term j · z‖₊)) (by simp)) _)

theorem term_pos {c} (p : 0 < c) (h : z ∈ A.zone 0 (coords m) c) (i) : 0 < ‖term j i z‖₊ :=
  norm_term (log_ne_of_mem h.1 le_rfl) i ▸ mul_pos (pow_pos (p.trans_le (h.2 _ (coord_mem 0 i))) _) (p.trans_le (h.2 _ (coord_mem 1 i)))

theorem nef_incidence (kind : ∀ y ∈ A.set 0, HasKind j y) : Nef (m := m) A fun z => -lg (incidence j z / ‖term j 0 z‖₊) := by
  have low {c} (p : 0 < c) (z : Pt (m + 1)) (h : z ∈ A.zone 0 (coords m) c) := (le_div_iff₀ (term_pos (j := j) p h 0)).2 (le_incidence j z)
  have period {c} (p : 0 < c) : IsPeriod (A.zone 0 (coords m) c) fun z => incidence j z / ‖term j 0 z‖₊ := by
    have r (k i) : IsTerm (A.zone 0 (coords m) c) fun z => coord z k i / coord z k 0 := .ratio _ ⟨c, p, fun _ h => h.2 _ (coord_mem k 0)⟩
    refine (IsPeriod.sum (s := .univ) (f := fun i z => term j i z / term j 0 z) (b := pw (ℓ ^ (-2 / 3 : ℝ))) (r := pw (ℓ : ℝ)⁻¹) (fun i _ => ?_) (fun z h => ?_) ?_).congr
      fun z _ => by simp [incidence, ← Finset.sum_div, ← NNReal.finset_sup_div, ← mul_div_assoc, max_div_div_right]
    · unfold term; induction ℓ ^ j with
      | zero => simpa using r 1 i
      | succ k h => convert h.mul (r 0 i) using 1; ext; simp; ring
    · have := abs_le.1 (kind _ h.1).2
      exact negPower_anti (le_min (Real.rpow_le_one_of_one_le_of_nonpos SteinbergRankThree.Bop.one_lt.le (by norm_num)) ((Real.le_logb_iff_rpow_le SteinbergRankThree.Bop.one_lt
        (Roots.size_pos (Roots.ne_of_log (kind _ h.1).1))).1 (by linarith [j.cast_nonneg (α := ℝ)])))
    · rw [powNeg_lt_powNeg_iff, ← Real.rpow_neg_one]; exact Real.rpow_lt_rpow_of_exponent_lt SteinbergRankThree.Bop.one_lt (by norm_num)
  refine ⟨⟨fun y => (slow_period (fun _ p => ⟨period p, _, negPower_pos _, low p⟩) y).map continuous_neg, by simp [incidence, term, coord]⟩,
    fun p q => isPeriod_subset ((period q).congr fun z h => (powNeg_neg_log ((negPower_pos _).trans_le (low q z h)).ne').symm) (A.zone_mono p le_rfl),
    fun p => ⟨_, fun z h => neg_le.1 (Potential.neg_le_log₂ (low p z h))⟩, ?_⟩
  filter_upwards [(Nef.low (A := A) (add_mem (single_mem (m := m) 0 0 (ℓ ^ j)) (single_mem 1 0 1)) (deg_nonneg (add_nonneg (by simp) (by simp)))).below] with B h c p z i
  have o := log_ne_of_mem i.1 le_rfl
  have w (k) := (p.trans_le (i.2 _ (coord_mem k 0))).ne'
  refine (h c p z i).trans (le_neg.1 ((Potential.log_le_log₂ ((negPower_pos _).trans_le (low p z i)) (div_le_div_of_nonneg_right ((incidence_le 0).2 (term_le_one o)).1 zero_le)).trans ?_))
  simp [Stokes.low, lg, norm_term o, Real.logb_mul, Real.logb_pow, w, Wall.coord]

theorem mem_tube (kind : HasKind j z.base) (h : pw (ℓ : ℝ)⁻¹ < incidence j z) : z ∈ Shtuka.tube _ _ j := by
  refine Cover.Points.mem_tube_iff.2 ⟨kind, le_of_not_ge fun l => h.not_ge (max_le ?_ (mul_le_of_le_one_right' (Finset.sup_le fun i _ => term_le_one kind.1 i)))⟩
  rw [Cover.Points.incidence_iff kind.1 _ kind.blur.le] at l
  rw [← sub_add_cancel (∑ i, term j i z) (∑ i, toC (z.period i) ^ ℓ ^ j * z.base.sharp (z.kernel i)), ← Finset.sum_sub_distrib]
  refine (IsUltrametricDist.nnnorm_add_le_max ..).trans (max_le (IsUltrametricDist.nnnorm_sum_le_of_forall_le fun i _ =>
    le_trans ?_ (negPower_anti (Nat.cast_inv_le_one ℓ))) l)
  have one (k) : ‖coord z k i‖₊ ≤ 1 := (Shtuka.wall_eq kind.1 ..).ge.trans (wall_le_one kind.1 k i)
  have b : ‖toC (z.period i)‖₊ ≤ 1 := by simpa using z.nnnorm_period_le i
  have near : ‖coord z 0 i - toC (z.period i)‖₊ ≤ pw 1 := le_trans (by
    simpa [coord, Pi.single_apply, apply_ite Curve.theta] using z.form_first (algebraMap ℚ_[ℓ] _ ∘ Pi.single i 1)) (mul_le_of_le_one_right' b)
  rw [show z.base.sharp (z.kernel i) = coord z 1 i by simp [coord, Shtuka.form, Shtuka.side, Shtuka.vector, dotProduct, Pi.single_apply], term, ← sub_mul,
    ← geom_sum₂_mul, nnnorm_mul, nnnorm_mul]
  grw [one, near, IsUltrametricDist.nnnorm_sum_le_of_forall_le (C := 1) fun _ _ => by grw [nnnorm_mul, nnnorm_pow, nnnorm_pow, one, b]; simp]; simp

theorem eventually_lattice (big : (10 * (m + 1)) ^ 6 ≤ ℓ) (int : Interior A (coords m) Y) (j) :
    ∀ᶠ V in Potential.fine Y, ∀ z ∈ V, ∀ y ∈ V, y ∈ Shtuka.tube _ _ j → z.lattice j ⊆ y.lattice j := by
  have b := int.bounded
  obtain ⟨U, near, μ, μ0, u, c, -, zone⟩ := int.around
  have o : 0 < ‖(Roots.unity : Roots ℂ_[ℓ])‖₊ := nnnorm_pos.2 Roots.unity_ne
  have eq (y : Roots ℂ_[ℓ]) : edge j y = max ‖(Roots.unity : Roots ℂ_[ℓ])‖₊ (‖y‖₊ ^ ‖(ℓ : ℚ_[ℓ])⁻¹ ^ j‖⁻¹) :=
    congrArg _ (NNReal.eq (Roots.norm_smul (by simp) y))
  have slow : Slow Y (edge j ·.base) := by
    simpa only [eq, sub_zero] using (Potential.slow_dist b 0).map (continuous_const.max (NNReal.continuous_rpow_const (by positivity)))
  have lt (y : Roots ℂ_[ℓ]) : edge j y < 1 := max_lt (Roots.norm_lt_one _) (Roots.norm_lt_one _)
  obtain ⟨ρ, ρ1, top⟩ : ∃ ρ < (1 : ℝ≥0), ∀ z ∈ U, edge j z.base ≤ ρ ^ 2 := by
    obtain ⟨r, l, _, _, h⟩ := (A.steady (coords m) c).out
    refine ⟨NNReal.sqrt (max ‖(Roots.unity : Roots ℂ_[ℓ])‖₊ (r.toNNReal ^ ‖(ℓ : ℚ_[ℓ])⁻¹ ^ j‖⁻¹)), ?_, fun z i => ?_⟩
    · rw [← NNReal.sqrt_one, NNReal.sqrt_lt_sqrt]; exact max_lt (Roots.norm_lt_one _) (NNReal.rpow_lt_one (by simpa) (inv_pos.2 (norm_pos_iff.2 (by simp))))
    · rw [NNReal.sq_sqrt, eq]; gcongr; exact (h z (A.zone_mono μ0.le le_rfl (zone i))).1.trans (Real.le_coe_toNNReal r)
  obtain ⟨R, large⟩ := u.site_large ρ1
  obtain ⟨t, -, net⟩ := (isCompact_closedBall (0 : Fin (m + 1) → ℚ_[ℓ]) R).elim_nhds_subcover (fun a => {s | ∀ z ∈ U, ‖z.site (s - a)‖₊ < _})
    fun a _ => (tendsto_sub_nhds_zero_iff.2 tendsto_id).eventually (u.site_small o)
  obtain ⟨τ, ρτ, τ1⟩ := exists_between ρ1
  filter_upwards [Potential.fine_subset near, t.eventually_all.2 fun a _ => (((Slow.of_max fun q => Potential.slow_vertical b (vertical_site a q)).map
    (continuous_pow 3)).div slow ⟨_, o, fun _ _ => le_sup_left⟩).le_or_ge τ1] with V sub h z i y k tube s (mem : ‖z.site s‖₊ ^ 2 ≤ edge j z.base)
  have bound {x : ℝ≥0} (l : x ^ 2 ≤ edge j z.base) : x ≤ ρ := le_of_pow_le_pow_left₀ two_ne_zero zero_le (l.trans (top z (sub i)))
  obtain ⟨a, n, small⟩ := mem_iUnion₂.1 (net (mem_closedBall_zero_iff.2 (not_lt.1 fun l => (bound mem).not_gt (large s l z (sub i)))))
  have move {z} (i : z ∈ U) {N} (p : N ≠ 0) : ‖z.site s‖₊ ^ N ≤ edge j z.base ↔ ‖z.site a‖₊ ^ N ≤ edge j z.base := by
    have : (0 : ℝ) < N := by positivity
    simp only [← NNReal.rpow_natCast, ← NNReal.le_rpow_inv_iff this]
    refine nn_le_iff ((NNReal.le_rpow_inv_iff this).2 ?_)
    have l := (small z i).le.trans (le_sup_left : _ ≤ edge j z.base)
    simpa [edge] using (pow_le_of_le_one zero_le (l.trans (lt _).le) p).trans l
  rw [move (sub i) two_ne_zero] at mem
  have pos (y) : 0 < edge j y := o.trans_le le_sup_left
  have := (div_lt_one (pos _)).1 ((h a n).resolve_right (fun h => ρτ.not_ge ((h z i).trans (by grw [div_le_iff₀ (pos _), pow_succ', mem, bound mem]))) y k)
  exact Shtuka.mem_lattice big tube ((move (sub k) four_ne_zero).2 ((pow_le_pow_of_le_one zero_le
    ((pow_le_one_iff_of_nonneg zero_le three_ne_zero).1 (this.trans (lt _)).le) (by omega)).trans this.le))

end SteinbergForms.Filling.Stokes
