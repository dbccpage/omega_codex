import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.NodeProducts

noncomputable section

namespace SteinbergRankThree.Coordinates.Cutoff
open Real Finset intervalIntegral Share

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] {z : Fin 3 → F} {B e r r' : ℝ} {m n k : ℕ} {x : Row} {ζ : F}

def depth (z : Fin 3 → F) (m : ℕ) (r : ℝ) : ℝ := ∫ t in 0..r, vol z m t / t

def reach (z : Fin 3 → F) (m : ℕ) (ζ : F) : ℝ := Metric.infDist ζ (dot z '' levelSubgroup₈ m)

theorem reach_nonneg : 0 ≤ reach z m ζ := Metric.infDist_nonneg

theorem reach_le (c : x ∈ levelSubgroup₈ m) : reach z m ζ ≤ ‖ζ - dot z x‖ := dist_eq_norm ζ _ ▸ Metric.infDist_le_dist_of_mem ⟨x, c, rfl⟩

theorem exists_nearest (z : Fin 3 → F) (m ζ) : ∃ x ∈ levelSubgroup₈ m, ‖ζ - dot z x‖ = reach z m ζ := by
  have c : IsCompact (levelSubgroup₈ m : Set Row) := RowVol.coe_levelSubgroup_eq_closedBall m ▸ isCompact_closedBall ..
  obtain ⟨_, ⟨x, c, rfl⟩, e⟩ := (c.image (dot z).continuous_of_finiteDimensional).exists_infDist_eq_dist ⟨_, 0, zero_mem (levelSubgroup₈ m), rfl⟩ ζ
  exact ⟨x, c, (e.trans (dist_eq_norm ..)).symm⟩

theorem binomNorm_nonneg : 0 ≤ binomNorm z m k x r := by unfold binomNorm; positivity

variable [IsUltrametricDist F]

theorem norm_sub_dot_le (l : ‖ζ - dot z x‖ ≤ r) (y) : ‖ζ - dot z y‖ ≤ max r ‖dot z (x - y)‖ := by
  grw [← sub_add_sub_cancel ζ (dot z x), IsUltrametricDist.norm_add_le_max, l, map_sub]

theorem norm_binom_le (l : ‖ζ - dot z x‖ ≤ r) : ‖(binom z m k).eval ζ‖ ≤ binomNorm z m k x r := by
  simp only [binom, binomNorm, Polynomial.eval_prod, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_X,
    inv_mul_eq_div, norm_prod, norm_div]
  gcongr; exact norm_sub_dot_le l _

variable (h : HasBoundedDistortion z B)
include h

theorem vol_div_mem (r) : vol z m r / r ∈ Set.Icc 0 (discVol z r / r) := by
  obtain n | p := lt_or_ge r 0
  · simp [vol, (n.trans_le (norm_nonneg _)).not_ge, discVol_div_nonneg]
  · exact ⟨div_nonneg (RowVol.nonneg _) p, div_le_div_of_nonneg_right (vol_le h) p⟩

theorem integrable_vol (a b) : IntervalIntegrable (fun r => vol z m r / r) MeasureTheory.volume a b :=
  (h.integrable a b).mono_fun' ((vol_mono h).measurable.div measurable_id).aestronglyMeasurable
    (.of_forall fun r => (abs_of_nonneg (vol_div_mem h r).1).trans_le (vol_div_mem h r).2)

theorem depth_sub (a b) : depth z m b - depth z m a = ∫ r in a..b, vol z m r / r :=
  integral_interval_sub_left (integrable_vol h ..) (integrable_vol h ..)

theorem depth_mono : Monotone (depth z m) := fun a b l => by
  rw [← sub_nonneg, depth_sub h]; exact integral_nonneg_of_forall l fun r => (vol_div_mem h r).1

theorem depth_nonneg (p : 0 ≤ r) : 0 ≤ depth z m r := integral_nonneg_of_forall p fun r => (vol_div_mem h r).1

theorem depth_le (p : 0 ≤ r) : depth z m r ≤ potential z r := by
  rw [potential]; exact integral_mono_on p (integrable_vol h ..) (h.integrable ..) fun r _ => (vol_div_mem h r).2

theorem depth_eq (p : 0 ≤ r) (l : B * r ≤ ℓ ^ m) : depth z m r = potential z r := by
  have := h.pos
  rw [potential]; exact integral_congr fun t v => by rw [vol_eq h (by grw [v.2, max_eq_right p, l])]

theorem le_depth {t : ℝ} (p : 0 ≤ t) : t ≤ depth z m (B * ℓ ^ m * exp t) := by
  have b : 0 < B * ℓ ^ m := mul_pos h.pos (pow_pos RowVol.pos m)
  have l := le_mul_of_one_le_right b.le (one_le_exp p)
  have e := depth_sub (m := m) h (B * ℓ ^ m) (B * ℓ ^ m * exp t)
  rw [integral_congr (g := fun r => (ℓ : ℝ) ^ (3 * m) * r⁻¹) fun r v => by rw [vol_large h ((le_min le_rfl l).trans v.1)]; rfl,
    integral_const_mul, integral_inv_of_pos b (b.trans_le l), mul_div_cancel_left₀ _ b.ne', log_exp] at e
  nlinarith [depth_nonneg (m := m) h b.le, one_le_pow₀ (n := 3 * m) RowVol.one_lt.le]

theorem binomNorm_eq (c : x ∈ levelSubgroup₈ m) (l : gap B m k ≤ r) : ∃ e, |e| ≤ slack B * log (k + 2) - 1 ∧
    binomNorm z m k x r = exp (e + k / ℓ ^ (3 * m) * (depth z m r - depth z m (gap B m k))) := by
  refine (ratio h c (le_refl k) l).imp fun e => .imp_right fun E => ?_
  rw [range_add_one, erase_insert (by simp)] at E
  rw [binomNorm, prod_div_distrib, E, depth_sub h, mul_div_cancel_right₀]
  exact (prod_pos fun t a => (gap_pos h m k).trans_le (gap_le h le_rfl (by grind))).ne'

theorem binomNorm_le (c : x ∈ levelSubgroup₈ m) (p : 0 ≤ r) (s : slack B * log (k + 2) ≤ e) :
    binomNorm z m k x r ≤ exp (e + k / ℓ ^ (3 * m) * depth z m r) := by
  obtain ⟨t, l, E⟩ := binomNorm_eq (k := k) h c (le_max_left _ r)
  refine le_trans (by unfold binomNorm; gcongr; exact le_max_right ..) (E.trans_le ?_)
  gcongr exp (?_ + _ * ?_)
  · linarith [le_abs_self t]
  · simp [(depth_mono h).map_max, depth_nonneg h p, depth_nonneg h (gap_pos h m k).le]

theorem le_binomNorm (c : x ∈ levelSubgroup₈ m) (g : 1 ≤ n * r) (s : slack B * log (↑(n * ℓ ^ (3 * m)) + 2) ≤ e) :
    exp (n * depth z m r - e) ≤ binomNorm z m (n * ℓ ^ (3 * m)) x r := by
  have b := h.one_le
  have q := RowVol.one_lt.le
  have p : 0 < r := pos_of_mul_pos_right (one_pos.trans_le g) n.cast_nonneg
  have u (k : ℕ) : k / ℓ ^ (3 * m) * depth z m (gap B m k) ≤ 1 := by
    grw [depth_le h (gap_pos h m k).le, h.potential_le (gap_pos h m k).le]
    calc _ = k / (ℓ * (k + 1) : ℝ) ^ 3 := by rw [gap, pow_mul']; field_simp
      _ ≤ _ := div_le_one_of_le₀ (by grw [← q, one_mul, ← le_self_pow₀] <;> simp) (by positivity)
  obtain ⟨t, l, E⟩ := binomNorm_eq (k := n * ℓ ^ (3 * m)) (r := r) h c <| by
    rw [gap, div_le_iff₀ (by positivity)]; push_cast
    calc _ ≤ n * r * ℓ ^ (3 * m) := by grw [← g, one_mul]; gcongr; omega
      _ = r * (1 * 1 * (n * ℓ ^ (3 * m) + 0)) := by ring
      _ ≤ _ := by gcongr; simp
  specialize u (n * ℓ ^ (3 * m))
  rw [E, exp_le_exp]
  rw [Nat.cast_mul, Nat.cast_pow, mul_div_cancel_right₀ _ (by positivity)] at u ⊢
  linarith [neg_abs_le t]

theorem reach_le_binomNorm (l : ‖ζ - dot z x‖ ≤ r) (g : 1 ≤ n * r) (s : slack B * log (↑(n * ℓ ^ (3 * m)) + 2) ≤ e) :
    exp (n * depth z m (reach z m ζ) - e) ≤ binomNorm z m (n * ℓ ^ (3 * m)) x r := by
  obtain ⟨y, c, E⟩ := exists_nearest z m ζ
  grw [depth_mono h (le_max_right r _), le_binomNorm h c (g.trans (by gcongr; exact le_max_left ..)) s]
  unfold binomNorm
  gcongr ∏ _ ∈ _, ?_ / _ with i
  have a := norm_sub_dot_le l (node m i)
  have b := (reach_le (node_mem m i)).trans a
  refine max_le (max_le (le_max_left ..) b) ?_
  rw [map_sub _ y, ← sub_add_sub_cancel _ ζ]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le (by rwa [norm_sub_rev, E]) a)

theorem potential_add_le {R : ℝ} (p : 0 ≤ r) (q : 0 ≤ e) (l : r + e ≤ R) : potential z (r + e) ≤ potential z r + e * (B ^ 3 * R ^ 2) := by
  have := h.pos
  rw [← sub_le_iff_le_add', h.potential_sub]
  refine (integral_mono_on (g := fun _ => B ^ 3 * R ^ 2) (by simpa) (h.integrable ..) (by simp) fun t v => ?_).trans (by simp [mul_left_comm])
  have := p.trans v.1
  grw [h.discVol_div_le, v.2, l]

end SteinbergRankThree.Coordinates.Cutoff
