import Gln.GaussianModel.TensorProducts.Hodge.GaussianHalves
import Gln.GaussianModel.TensorProducts.Crossing.Frame
import Gln.GaussianModel.TensorProducts.FibreProduct.Rational
import Gln.GaussianModel.TensorProducts.CutsAndConvexity.Defs
import Gln.GaussianModel.FormsAsCovers.ShtukaGraph.Horoball.FarCycleUnitDivisor

noncomputable section
namespace GaussianTensorProducts.Hodge
open Grand Grand.𝔸 Grand.Limit Set Real MeasureTheory
open FormsAsCovers.Tube (ι diag)
open FormsAsCovers.Graph
open GaussianTensorProducts.Cross (act)
open scoped Matrix RealInnerProductSpace

variable {n : ℕ} {c : Chain n} {ρ w x t σ B : ℝ} {u : Euc (Fin n)} {g : GL (Fin n) ℝ}

variable (n) in
def scale (B : ℝ) : ℝ := 2 * ((n + 1) ^ 2 * big B)

theorem one_le_scale : 1 ≤ scale n B :=
  one_le_mul_of_one_le_of_one_le one_le_two (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) (one_le_big _))

theorem scale_pos : 0 < scale n B := one_pos.trans_le one_le_scale

theorem inv_scale_mul : (scale n B)⁻¹ * ((n + 1) ^ 2 * big B) < 1 := by
  have := big_pos B
  rw [inv_mul_lt_one₀ scale_pos]; exact lt_two_mul_self (by positivity)

theorem eq_zero_of_short (s : IsSmall B g) {v} (l : ‖act g.1 (ι v)‖ ≤ (scale n B)⁻¹) : v = 0 := by
  have := Cross.norm_act_le (big_pos B).le (fun i j => (s i j).2.trans (le_big B)) (g.1 *ᵥ (ι v).ofLp)
  have k : ‖g.1 *ᵥ (ι v).ofLp‖ ≤ (scale n B)⁻¹ :=
    (pi_norm_le_iff_of_nonneg (inv_pos.2 scale_pos).le).2 fun i => (PiLp.norm_apply_le (act g.1 (ι v)) i).trans l
  have p := big_pos B
  grw [k, Cross.act_eq, Matrix.mulVec_mulVec, g.inv_mul, Matrix.one_mulVec, mul_comm] at this
  ext i
  have : |(v i : ℝ)| < 1 := ((PiLp.norm_apply_le _ i).trans this).trans_lt inv_scale_mul
  exact Int.abs_lt_one_iff.1 (mod_cast this)

theorem mem_points_iff (s : Stays ((Chain.join g 1)⁻¹ • c)) (m : t ∈ timesAt c (position (Chain.join g 1))) : u ∈ points c t ↔ ∃ v, act g.1 (ι v) = u := by
  obtain ⟨r, a⟩ := Horoball.stays_move.1 s
  have e (u : Euc (Fin n)) : u ∈ points c (c.time 1 r) ↔ ∃ v, act g.1 (ι v) = u := (Horoball.mem_points a.atomic).trans <| by
    rw [a.eq, Horoball.mem_lat]; exact exists_congr fun _ => (WithLp.toLp_injective 2).eq_iff.symm
  rw [← e, GraphBandOrders.points_eq m ⟨a.sharp, a.atomic.time_mem 1, g.1, by rw [Cross.position_join, neg_neg, exp_log (abs_pos.2 g.det_ne_zero)], Set.ext e⟩]

theorem _root_.GaussianTensorProducts.Reaches.start_mem (h : Reaches B c σ) : finish c σ - densityTime c σ ∈ timesAt c σ :=
  timesAt_eq c σ ▸ ⟨le_rfl, sub_lt_self _ h.dwell_pos⟩

theorem _root_.GaussianTensorProducts.Reaches.thick (h : Reaches B c σ) : Thick c (scale n B)⁻¹ (finish c σ - densityTime c σ) := by
  have m := h.start_mem
  obtain ⟨g, small, s, rfl⟩ := h
  refine thick_of_basis (u := fun j => act g.1 (Pi.single j 1)) (fun j => (mem_points_iff s m).2 ⟨Pi.single j 1, by simp⟩) (fun j => ?_) fun l o => ?_
  · have := (inv_pos.2 (scale_pos (n := n) (B := B))).le
    grw [Cross.norm_act_le (big_pos B).le fun i j => (small i j).1.trans (le_big B)]
    simpa [Pi.norm_single] using inv_scale_mul
  refine WithLp.ofLp_injective 2 (Matrix.eq_zero_of_vecMul_eq_zero g.det_ne_zero (funext fun j => ?_))
  simpa [Entry.inner_eq_dot, Cross.act_eq, Matrix.vecMul, dotProduct] using o j

theorem _root_.GaussianTensorProducts.Reaches.tidy (h : Reaches B c σ) : Tidy c (scale n B)⁻¹ (finish c σ) := fun t l => by
  have m : max t (finish c σ - densityTime c σ) ∈ timesAt c σ := timesAt_eq c σ ▸ ⟨le_max_right .., max_lt l (sub_lt_self _ h.dwell_pos)⟩
  obtain ⟨g, small, s, rfl⟩ := h
  refine ⟨c.isLowerSet_times 1 (le_max_left ..) m.2.1, fun u k short => ?_⟩
  obtain ⟨v, rfl⟩ := (mem_points_iff s m).1 (FormsAsCovers.Tube.points_mono c (le_max_left ..) k)
  simp [eq_zero_of_short small short]

theorem hasSum_frame (pos : 0 < w) (g : GL (Fin n) ℝ) :
    HasSum (fun v => exp (-π * (‖act g.1 (ι v)‖ / w) ^ 2)) (∑' v, bell n w ((Chain.join g 1).1 *ᵥ rat v)) := by
  have := FormsAsCovers.Tube.hasSum_diag (Horoball.level_join (g := g) (level_bell pos).dvd)
  simp only [Test.act_apply, inv_inv] at this
  refine this.congr_fun fun v => ?_
  rw [Horoball.join_apply, bell_apply pos]
  simp only [finite_vec, FormsAsCovers.Tube.finite_diag_mem, ite_true, real_vec]; rfl

theorem _root_.GaussianTensorProducts.Reaches.mass (h : Reaches B c σ) (m : t ∈ timesAt c σ) (pos : 0 < w) :
    |w ^ n * exp σ - c.mass 1 t (bell n w)| ≤ w ^ n * exp σ * (exp (-(w / scale n B) ^ 2) * crowd n (scale n B)⁻¹ (2 * w⁻¹)) := by
  obtain ⟨g, small, s, rfl⟩ := h
  let f : (Fin n → ℤ) →+ Euc (Fin n) := .mk' (fun v => act (Horoball.dual g).1 (ι v)) (by simp)
  have long (v) : ‖f v‖ ≤ (scale n B)⁻¹ → v = 0 := eq_zero_of_short (g := Horoball.dual g) fun i j => (small j i).symm
  let e : (Fin n → ℤ) ≃ points c t := .ofBijective (fun v => ⟨_, (mem_points_iff s m).2 ⟨v, rfl⟩⟩)
    ⟨fun a b h => FormsAsCovers.Tube.ι_injective (WithLp.ofLp_injective 2 (Matrix.mulVec_injective_of_isUnit g.isUnit congr(($h).1.ofLp))),
      fun u => ((mem_points_iff s m).1 u.2).imp fun _ => Subtype.ext⟩
  have a := (e.hasSum_iff.2 (hasSum_mass m.1 m.2.1 pos)).unique (hasSum_frame pos g)
  have b := FormsAsCovers.Tube.tsum_mirror ((Chain.join g 1)⁻¹ • bell n w)
  have d : (Chain.join g 1)⁻¹.1ᵀ = (Chain.join (Horoball.dual g) 1).1 := congrArg Units.val Horoball.join_dual
  simp only [Chain.mirror_act_apply, Test.act_apply, inv_inv, mirror_bell pos, Test.smul_apply, smul_eq_mul, tsum_mul_left, d] at b
  have k := hasSum_ite_sub_hasSum (hasSum_frame (inv_pos.2 pos) (Horoball.dual g)) 0
  rw [show exp (-π * (‖act (Horoball.dual g).1 (ι 0)‖ / w⁻¹) ^ 2) = 1 by simp] at k
  have p : absDet (Chain.join g 1)⁻¹ = exp (position (Chain.join g 1)) := by rw [position, exp_neg, exp_log (absDet_pos _), map_inv]
  rw [a, ← b, p, ← mul_assoc, mul_comm (exp _), abs_sub_comm, ← mul_sub_one, abs_of_nonneg (mul_nonneg (by positivity) (k.nonneg fun _ => by positivity))]
  gcongr
  refine hasSum_le_of_sum_le k fun s => ?_
  grw [← sum_le_crowd f (inv_pos.2 scale_pos) long (by positivity) s, Finset.mul_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  split_ifs with ne
  · positivity
  have := scale_pos (n := n) (B := B)
  have : (w / scale n B) ^ 2 ≤ (‖f v‖ * w) ^ 2 := by rw [div_eq_inv_mul]; gcongr; exact le_of_not_ge (mt (long v) ne)
  rw [← exp_add, exp_le_exp, show ‖f v‖ / (2 * w⁻¹) = ‖f v‖ * w / 2 by field_simp, div_inv_eq_mul]
  change -π * (‖f v‖ * w) ^ 2 ≤ _
  nlinarith [two_le_pi, sq_nonneg (‖f v‖ * w)]

theorem eq_cell {φ : Test (Fin n) ℝ} (h : φ.level = 1) : φ = Test.cell (φ.slice 0) 0 1 := by
  ext v
  rw [Test.cell_apply _ _ one_ne_zero, sub_zero]
  split_ifs with m
  · exact ((FormsAsCovers.Tube.fits h.dvd).periodic (y := vec (real v) 0) (by simp) (by simpa)).trans (by simp)
  exact by_contra fun ne => m (by simpa using (FormsAsCovers.Tube.fits h.dvd).support ne)

def lag (c : Chain n) (σ : ℝ) : ℝ := c.G ((dilation n σ)⁻¹ • Chain.origin n)

theorem smul_mem_points : exp (σ / n) • u ∈ points (dilation n σ • c) t ↔ u ∈ points c (t + lag c σ) := by
  rw [lag, dilation, ← FormsAsCovers.Tube.points_smul]
  simp [stretch]

theorem mem_times_dilation : t ∈ (dilation n σ • c).times 1 ↔ t + lag c σ ∈ c.times 1 := Chain.mem_times_smul ..

theorem Tidy.tidy_of_dilation (h : Tidy (dilation n σ • c) (exp (σ / n) * ρ) x) : Tidy c ρ (x + lag c σ) := fun t l => by
  obtain ⟨a, b⟩ := h (t - lag c σ) (by linarith)
  refine ⟨by simpa using mem_times_dilation.1 a, fun u m s => ?_⟩
  simpa using b (exp (σ / n) • u) (smul_mem_points.2 (by simpa)) (by grw [norm_smul, s]; simp)

theorem dirty_of_dirty_dilation_smul (h : Dirty (dilation n σ • c) (exp (σ / n) * ρ) x) : Dirty c ρ (x + lag c σ) := fun m => by
  obtain ⟨u, a, b, d⟩ := h (mem_times_dilation.2 m)
  exact ⟨(exp (σ / n))⁻¹ • u, smul_mem_points.1 (by simpa), by simpa, by simpa [norm_smul, inv_mul_le_iff₀ (exp_pos _)]⟩

theorem Tidy.early_dilation (h : Tidy (dilation n σ • c) ρ x) (z : c.z = 0) (pos : 0 < w) :
    early (dilation n σ • c) x w = early c (x + lag c σ) ((exp (σ / n))⁻¹ * w) := by
  rw [early_eq, early_eq, ← (measurePreserving_add_right volume (lag c σ)).setIntegral_preimage_emb (measurableEmbedding_addRight _) _ (Iio (x + _)),
    preimage_add_const_Iio, add_sub_cancel_right]
  refine setIntegral_congr_fun measurableSet_Iio fun t l => congrArg (· - 1) ?_
  let e : points c (t + lag c σ) ≃ points (dilation n σ • c) t :=
    (MulAction.toPerm (Units.mk0 _ (exp_ne_zero (σ / n)))).subtypeEquiv fun _ => smul_mem_points.symm
  refine (e.hasSum_iff.2 (hasSum_mass (by simpa) (h t l).1 pos)).unique
    ((hasSum_mass z (mem_times_dilation.1 (h t l).1) (by positivity)).congr_fun fun u => ?_)
  change exp (-π * (‖exp (σ / n) • u.1‖ / w) ^ 2) = _
  rw [norm_smul, norm_of_nonneg (exp_pos _).le]; field_simp

end GaussianTensorProducts.Hodge
