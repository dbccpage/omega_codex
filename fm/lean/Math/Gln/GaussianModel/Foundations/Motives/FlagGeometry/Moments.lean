import Gln.GaussianModel.Foundations.Motives.FlagGeometry.Basic
import Gln.GaussianModel.Foundations.Motives.FlagGeometry.YoungConvexFunctions

noncomputable section
namespace GaussianFoundations.Flag
open MeasureTheory Set Filter Topology ENNReal
variable {α β γ : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  [Lattice γ] [BoundedOrder γ] [RankLattice γ] {φ : ℝ → ℝ} {k s t : ℝ} {f : Map α β} (x y y' z z' : Flag α) (a b c : ℝ)

theorem integrable_excess : Integrable (fun p => max (p.1 - p.2 - c) 0) (joint y z) :=
  (((memLp_sub y z).integrable one_le_two).sub' (integrable_const c)).pos_part

@[simp] theorem excess_nonneg : 0 ≤ excess y z c := integral_nonneg fun _ => le_max_right ..
theorem integrates_excess : Integrates (fun t => exc (y (t + c)) (z t)) (excess y z c) := integrates_excess_shift y z c

theorem excess_eq : excess y z c = (dist (y.shift (-c)) z + y.mean - z.mean - rk (⊤ : α) * c) / 2 := by
  have := ((integrates_excess y z c).mul 2).unique ((integrates_dist (y.shift (-c)) z).add (integrates_rk_sub (y.shift (-c)) z))
    fun t => by simp [dist_eq_two_mul_excess]
  rw [mean_shift] at this; linarith

theorem excess_triangle : excess x z (a + b) ≤ excess x y a + excess y z b := by
  simp only [excess_eq, neg_add, ← shift_shift]
  linarith [dist_triangle ((x.shift (-a)).shift (-b)) (y.shift (-b)) z, dist_shift (x.shift (-a)) y (-b)]

theorem excess_add_le [CompleteSpace α] : excess (y + y') (z + z') (a + b) ≤ excess y z a + excess y' z' b := by
  have := dist_add_add_le (y.shift (-a)) z (y'.shift (-b)) z'
  rw [add_shift, shift_add, shift_shift] at this
  simp only [excess_eq, neg_add, mean_add]; linarith

theorem excess_smul (h : 0 ≤ s) : excess (s • y) (s • z) (s * c) = s * excess y z c := by
  rw [excess, excess, smul_eq _ h, smul_eq _ h, integral_joint_comp .., ← integral_const_mul]
  simp [mul_max_of_nonneg _ _ h, mul_sub]

theorem excess_self (h : 0 ≤ s) : excess y y s = 0 := (integrates_excess y y s).unique .zero fun _ => excess_eq_zero₂.2 (y.step_le (by simpa))

theorem Map.IsSpec.excess_le (h : f.IsSpec) (y z : Flag α) (c) : excess (y.map f) (z.map f) c ≤ excess y z c := by
  simp only [excess_eq, h.mean, ← map_shift, ← h.rk_eq ⊤, f.top]; gcongr; exact h.dist_le ..

theorem antitone_excess : Antitone (excess y z) := fun _ _ l => (integrates_excess ..).le (integrates_excess ..) fun _ => by gcongr

theorem continuous_excess : Continuous fun p : Flag α × Flag α => excess p.1 p.2 c := by
  have : Continuous fun y : Flag α => y.shift (-c) := (Isometry.of_dist_eq (by simp)).continuous
  have := this.fst'.dist continuous_snd
  simp only [excess_eq]; fun_prop

theorem ofReal_excess : .ofReal (excess y z c) = ∫⁻ p, .ofReal (p.1 - p.2 - c) ∂joint y z := by
  rw [excess, ofReal_integral_eq_lintegral_ofReal (integrable_excess ..) (.of_forall (by simp))]; simp

theorem cost_diffMean_swap (φ : ℝ → ℝ) : cost φ z y = cost (fun x => φ (-x)) y z := by
  rw [cost, joint_swap y z]; exact (lintegral_map_equiv _ .prodComm).trans (by simp [cost, MeasurableEquiv.prodComm])

theorem IsYoung.cost_meanDeviation_eq_lintegral_excess (h : IsYoung φ) (y z : Flag α) :
    cost φ y z = ∫⁻ c, .ofReal (excess y z c) ∂h.upper + ∫⁻ c, .ofReal (excess z y c) ∂h.neg.upper := by
  rw [cost, h.lintegral_eq (by fun_prop)]; simp only [ofReal_excess]
  exact congrArg _ (lintegral_congr fun c => (cost_diffMean_swap y z (· - c)).symm)

theorem cost_functional_comp_eq {ψ χ : ℝ → ℝ} (h : Score ψ) (h' : Score χ) (m : Measurable φ) :
    cost φ (y.comp ψ h) (z.comp χ h') = ∫⁻ p, .ofReal (φ (ψ p.1 - χ p.2)) ∂joint y z := by
  have := h.mono.measurable; have := h'.mono.measurable
  rw [cost, joint_comp, lintegral_map (by fun_prop) (by fun_prop)]

theorem cost_differenceMean_smul (m : Measurable φ) (h : 0 ≤ s) : cost φ (s • y) (s • z) = cost (fun x => φ (s * x)) y z := by
  rw [smul_eq _ h, smul_eq _ h, cost_functional_comp_eq _ _ _ _ m]; simp [cost, mul_sub]

theorem cost_auxFunctional_shift (m : Measurable φ) : cost φ (y.shift c) (z.shift c) = cost φ y z := by
  rw [shift, shift, cost_functional_comp_eq _ _ _ _ m]; simp [cost]

theorem cost_differenceMean_zero (m : Measurable φ) : cost φ y 0 = ∫⁻ x, .ofReal (φ x) ∂y.law := by
  rw [← joint_fst y y, lintegral_map (by fun_prop) measurable_fst]; simpa using cost_functional_comp_eq y y .id (.const 0) m

theorem cost_diffMean_sq : cost (· ^ 2) y z = .ofReal (d2 y z ^ 2) := by
  rw [d2_sq_eq_integral, ofReal_integral_eq_lintegral_ofReal (memLp_sub y z).integrable_sq (.of_forall fun _ => sq_nonneg _), cost]

theorem Map.IsEmb.cost (h : f.IsEmb) (φ) (y z : Flag α) : cost φ (y.map f) (z.map f) = cost φ y z := by simp only [Flag.cost, h.joint]

namespace IsYoung
variable (h : IsYoung φ)
include h

theorem cost_differenceMean_mono {y y' : Flag α} {z z' : Flag β} (up : ∀ c ≥ 0, excess y y' c ≤ excess z z' c) (down : ∀ c ≥ 0, excess y' y c ≤ excess z' z c) :
    cost φ y y' ≤ cost φ z z' := by
  rw [h.cost_meanDeviation_eq_lintegral_excess, h.cost_meanDeviation_eq_lintegral_excess]
  exact add_le_add (lintegral_mono_ae (h.ae_nonneg.mono fun c l => ofReal_le_ofReal (up c l)))
    (lintegral_mono_ae (h.neg.ae_nonneg.mono fun c l => ofReal_le_ofReal (down c l)))

theorem cost_meanDeviation_le_of_excess_le {x x' : Flag α} {y y' : Flag β} {z z' : Flag γ} (p : 0 ≤ s) (q : 0 ≤ t)
    (up : ∀ c, excess x x' c ≤ s * excess y y' c + t * excess z z' c) (down : ∀ c, excess x' x c ≤ s * excess y' y c + t * excess z' z c) :
    cost φ x x' ≤ .ofReal s * cost φ y y' + .ofReal t * cost φ z z' := by
  have key (m : Measure ℝ) {F G H : ℝ → ℝ} (a : Antitone G) (l : ∀ c, F c ≤ s * G c + t * H c) :
      ∫⁻ c, .ofReal (F c) ∂m ≤ .ofReal s * ∫⁻ c, .ofReal (G c) ∂m + .ofReal t * ∫⁻ c, .ofReal (H c) ∂m := by
    rw [← lintegral_const_mul' _ _ ofReal_ne_top, ← lintegral_const_mul' _ _ ofReal_ne_top, ← lintegral_add_left (a.measurable.ennreal_ofReal.const_mul _)]
    exact lintegral_mono fun c => (ofReal_le_ofReal (l c)).trans (ofReal_add_le.trans (by rw [ofReal_mul p, ofReal_mul q]))
  simp only [h.cost_meanDeviation_eq_lintegral_excess]
  exact (add_le_add (key _ (antitone_excess _ _) up) (key _ (antitone_excess _ _) down)).trans (le_of_eq (by ring))

theorem cost_diffMean_self (y : Flag α) : cost φ y y = 0 := by
  have := h.continuous
  rw [cost, joint_self, lintegral_map (by fun_prop) (by fun_prop)]; simp [h.zero]

theorem cost_diffMean_map_le (s : f.IsSpec) (y z : Flag α) : cost φ (y.map f) (z.map f) ≤ cost φ y z :=
  h.cost_differenceMean_mono (fun _ _ => s.excess_le ..) fun _ _ => s.excess_le ..

theorem lowerSemicontinuous : LowerSemicontinuous fun p : Flag α × Flag α => cost φ p.1 p.2 := by
  have key (m : Measure ℝ) : LowerSemicontinuous fun p : Flag α × Flag α => ∫⁻ c, .ofReal (excess p.1 p.2 c) ∂m :=
    lowerSemicontinuous_iff_le_liminf.2 fun p => le_trans
      (lintegral_mono fun c => ((continuous_ofReal.comp (continuous_excess c)).tendsto p).liminf_eq.ge)
      (lintegral_liminf_le fun _ => (antitone_excess _ _).measurable.ennreal_ofReal)
  simp only [h.cost_meanDeviation_eq_lintegral_excess]; exact (key _).add ((key _).comp continuous_swap)

theorem cost_diffMean_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {y z : ι → Flag α} {a b : Flag α} {C} (hy : Tendsto y l (𝓝 a))
    (hz : Tendsto z l (𝓝 b)) (e : ∀ᶠ i in l, cost φ (y i) (z i) ≤ C) : cost φ a b ≤ C :=
  (h.lowerSemicontinuous.isClosed_preimage C).mem_of_tendsto (hy.prodMk_nhds hz) e

variable [CompleteSpace α]

theorem cost_differenceMean_add_le (y z x : Flag α) : cost φ (y + x) (z + x) ≤ cost φ y z := by
  apply h.cost_differenceMean_mono <;> intro c _ <;> simpa [excess_self] using excess_add_le _ x _ x c 0

theorem cost_diffMean_convex (y y' z z' : Flag α) (p : 0 ≤ s) (q : 0 ≤ t) (e : s + t = 1) :
    cost φ (s • y + t • y') (s • z + t • z') ≤ .ofReal s * cost φ y z + .ofReal t * cost φ y' z' := by
  apply h.cost_meanDeviation_le_of_excess_le p q <;> intro c <;> rw [← excess_smul _ _ _ p, ← excess_smul _ _ _ q] <;>
    exact le_trans (by rw [← add_mul, e, one_mul]) (excess_add_le ..)

theorem cost_diffMean_mid_le (y y' z z' : Flag α) : 2 * cost φ (mid y y') (mid z z') ≤ cost φ y z + cost φ y' z' := by
  have := h.cost_diffMean_convex (s := 2⁻¹) (t := 2⁻¹) y y' z z' (by simp) (by simp) (by norm_num)
  rw [← Flag.smul_add _ _ (by simp), ← Flag.smul_add _ _ (by simp), ← mul_add, ofReal_inv_of_pos two_pos, ofReal_ofNat] at this
  exact (mul_le_iff_le_inv (by simp) (by simp)).2 this

end IsYoung

theorem momentDist_comm (k) : dk k y z = dk k z y := by rw [dk, cost_diffMean_swap]; simp [dk]
theorem momentDist_self (h : 1 ≤ k) : dk k y y = 0 := by simp [dk, (IsYoung.rpow h).cost_diffMean_self, one_pos.trans_le h]
theorem Map.IsEmb.dk (h : f.IsEmb) (k) (y z : Flag α) : dk k (y.map f) (z.map f) = dk k y z := by simp only [Flag.dk, h.cost]

theorem Map.IsSpec.momentDist_map_le (h : f.IsSpec) (l : 1 ≤ k) (y z : Flag α) : dk k (y.map f) (z.map f) ≤ dk k y z :=
  rpow_le_rpow ((IsYoung.rpow l).cost_diffMean_map_le h y z) (by positivity)

variable {y z} in
theorem momentDist_le_iff (h : 0 < k) {C} : dk k y z ≤ C ↔ cost (|·| ^ k) y z ≤ C ^ k := rpow_inv_le_iff h

theorem momentDist_eq_eLpNorm (h : 0 ≤ k) : dk k y z = eLpNorm' (fun p => p.1 - p.2) k (joint y z) := by
  simp [dk, cost, eLpNorm', Real.enorm_eq_ofReal_abs, ofReal_rpow_of_nonneg (abs_nonneg _) h]

@[simp] theorem momentDist_one : dk 1 y z = .ofReal (dist y z) := by
  rw [dist_def, ofReal_integral_eq_lintegral_ofReal ((memLp_sub y z).integrable one_le_two).abs (.of_forall (by simp))]; simp [dk, cost]

@[simp] theorem momentDist_two : dk 2 y z = .ofReal (d2 y z) := by
  simpa [dk, cost_diffMean_sq, ofReal_pow] using rpow_rpow_inv two_ne_zero (.ofReal (d2 y z))

variable {y z} in
theorem momentDist_eq_zero (h : 1 ≤ k) : dk k y z = 0 ↔ y = z := by
  refine ⟨fun e => ?_, fun e => e ▸ momentDist_self y h⟩
  rw [momentDist_eq_eLpNorm _ _ (by linarith), eLpNorm'_eq_zero_iff (by linarith) (by fun_prop)] at e
  exact eq_of_ae (e.mono fun _ => sub_eq_zero.1)

theorem momentDist_smul (h : 0 < k) (p : 0 ≤ s) : dk k (s • y) (s • z) = .ofReal s * dk k y z := by
  rw [dk, cost_differenceMean_smul _ _ (by fun_prop) p, ← rpow_rpow_inv h.ne' (.ofReal s), dk, ← mul_rpow_of_nonneg _ _ (by positivity), ofReal_rpow_of_nonneg p h.le]
  simp only [cost, ← lintegral_const_mul' _ _ ofReal_ne_top, abs_mul, abs_of_nonneg p, Real.mul_rpow p (abs_nonneg _), ofReal_mul (Real.rpow_nonneg p k)]

theorem momentDist_le_add (h : 1 ≤ k) {x x' : Flag α} {y y' : Flag β} {z z' : Flag γ} (up : ∀ a b, excess x x' (a + b) ≤ excess y y' a + excess z z' b)
    (down : ∀ a b, excess x' x (a + b) ≤ excess y' y a + excess z' z b) : dk k x x' ≤ dk k y y' + dk k z z' := by
  have pos : 0 < k := by linarith
  have key {A B : ℝ} (a : dk k y y' < .ofReal A) (b : dk k z z' < .ofReal B) : dk k x x' ≤ .ofReal (A + B) := by
    have pA := ofReal_pos.1 (pos_of_gt a); have pB := ofReal_pos.1 (pos_of_gt b)
    obtain ⟨s, t, p, q, e, eA, eB⟩ : ∃ s t : ℝ, 0 < s ∧ 0 < t ∧ s + t = 1 ∧ s⁻¹ * A = A + B ∧ t⁻¹ * B = A + B :=
      ⟨A / (A + B), B / (A + B), by positivity, by positivity, by field_simp, by field_simp, by field_simp⟩
    have a : dk k (s⁻¹ • y) (s⁻¹ • y') ≤ .ofReal (A + B) := by rw [momentDist_smul _ _ pos (by positivity), ← eA, ofReal_mul' pA.le]; gcongr
    have b : dk k (t⁻¹ • z) (t⁻¹ • z') ≤ .ofReal (A + B) := by rw [momentDist_smul _ _ pos (by positivity), ← eB, ofReal_mul' pB.le]; gcongr
    rw [momentDist_le_iff pos] at *
    refine ((IsYoung.rpow h).cost_meanDeviation_le_of_excess_le p.le q.le ?_ ?_).trans ((add_le_add (mul_le_mul_right a _) (mul_le_mul_right b _)).trans ?_)
    rotate_right; rw [← add_mul, ← ofReal_add p.le q.le, e, ofReal_one, one_mul]
    all_goals intro c; rw [← excess_smul _ _ _ p.le, ← excess_smul _ _ _ q.le]
    · simpa [Flag.smul_smul, p.le, q.le, p.ne', q.ne', ← add_mul, e] using up (s * c) (t * c)
    · simpa [Flag.smul_smul, p.le, q.le, p.ne', q.ne', ← add_mul, e] using down (s * c) (t * c)
  refine le_of_forall_gt_imp_ge_of_dense fun C l => ?_
  obtain ⟨A, a, B, b, l⟩ := exists_add_lt_of_add_lt l
  obtain ⟨A, -, a, a'⟩ := lt_iff_exists_real_btwn.1 a
  obtain ⟨B, -, b, b'⟩ := lt_iff_exists_real_btwn.1 b
  exact (key a b).trans (ofReal_add_le.trans ((add_le_add a'.le b'.le).trans l.le))

theorem momentDist_triangle (h : 1 ≤ k) : dk k x z ≤ dk k x y + dk k y z :=
  momentDist_le_add h (excess_triangle x y z) fun a b => by simpa only [add_comm] using excess_triangle z y x b a

theorem d2_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {y z : ι → Flag α} {a b : Flag α} {C} (hy : Tendsto y l (𝓝 a))
    (hz : Tendsto z l (𝓝 b)) (e : ∀ᶠ i in l, d2 (y i) (z i) ≤ C) : d2 a b ≤ C := by
  have := IsYoung.sq.cost_diffMean_le_of_tendsto (C := .ofReal (C ^ 2)) hy hz (e.mono fun i l => by rw [cost_diffMean_sq]; gcongr; simp)
  rw [cost_diffMean_sq, ofReal_le_ofReal_iff (sq_nonneg C)] at this
  exact le_of_sq_le_sq this ((d2_nonneg ..).trans e.exists.choose_spec)

variable [CompleteSpace α]

theorem momentDist_add_add_le (h : 1 ≤ k) : dk k (y + y') (z + z') ≤ dk k y z + dk k y' z' := 
  momentDist_le_add h (fun _ _ => excess_add_le ..) fun _ _ => excess_add_le ..

theorem momentDist_add_le (h : 1 ≤ k) : dk k (y + x) (z + x) ≤ dk k y z := by simpa [momentDist_self _ h] using momentDist_add_add_le y x z x h

theorem momentDist_mid_le (h : 1 ≤ k) : 2 * dk k (mid y y') (mid z z') ≤ dk k y z + dk k y' z' := by
  rw [← ofReal_ofNat, ← momentDist_smul _ _ (by linarith) (by simp), two_smul_mid, two_smul_mid]; exact momentDist_add_add_le _ _ _ _ h

end GaussianFoundations.Flag
