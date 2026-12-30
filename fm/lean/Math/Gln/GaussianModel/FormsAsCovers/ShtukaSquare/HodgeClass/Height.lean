import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Growth
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Generic

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Filter Topology Real
variable {n a : ℕ} {c : Chain n} {μ ν : Measure (Fin n → 𝔸)} {r R : ℝ}

theorem integral_spread_bell (μ : Measure (Fin n → 𝔸)) (R) : ∫ x, spread R (bell n) x ∂μ = (R ^ n)⁻¹ * gaussianMass μ R := integral_const_mul ..

theorem integral_spread_bell_eq_heat (t : IsTransform μ ν) (p : 0 < R) : ∫ x, spread R (bell n) x ∂μ = gaussianMass ν R⁻¹ := by rw [← t.eq', mirror_spread p, mirror_bell, gaussianMass]

theorem heat_inv_le_heat_one (i : Integrates μ) (l : 1 ≤ R) : gaussianMass μ R⁻¹ ≤ gaussianMass μ 1 :=
  integral_mono (i _) (i _) fun x => by simpa using widen_bell_le (by positivity) (inv_le_one_of_one_le₀ l) x

theorem integral_term (i : Integrates μ) (a j) :
    ∫ x, term n a j x ∂μ = factor n a * ((2 ^ j : ℝ) ^ a)⁻¹ * (((2 ^ j : ℝ) ^ n)⁻¹ * gaussianMass μ (2 ^ j) + gaussianMass μ (2 ^ j)⁻¹) := by
  simp only [term, Test.smul_apply, Test.add_apply, smul_eq_mul]
  rw [integral_const_mul, integral_add (i _) (i _), integral_spread_bell, mirror_spread (by positivity), mirror_bell]; rfl

def whole (c : Chain n) : Measure (Fin n → 𝔸) := tail c + middle c + tail c.mirror

theorem tail_le_whole : tail c ≤ whole c := Measure.le_add_right (Measure.le_add_right le_rfl)
theorem middle_le_whole : middle c ≤ whole c := Measure.le_add_right (Measure.le_add_left le_rfl)
theorem mirror_le_whole : tail c.mirror ≤ whole c := Measure.le_add_left le_rfl

theorem height_nonneg (a) (c : Chain n) : 0 ≤ height a c := tsum_nonneg fun j => (isTheta_term a j).divisor_nonneg c

namespace IsProper
variable (h : IsProper c)
include h

theorem integrates_whole : Integrates (whole c) := fun φ => ((h.integrates φ).add_measure ((isTransform_middle c).left φ)).add_measure (h.mirror.integrates φ)

theorem integral_whole (φ : Test (Fin n) ℝ) : ∫ x, φ x ∂whole c = (∫ x, φ x ∂tail c) + (∫ x, φ x ∂middle c) + ∫ x, φ x ∂tail c.mirror := by
  have i := (isTransform_middle c).left φ
  rw [whole, integral_add_measure ((h.integrates φ).add_measure i) (h.mirror.integrates φ), integral_add_measure (h.integrates φ) i]

theorem divisor_term (a j) : divisor c (term n a j) = ∫ x, term n a j x ∂whole c := by rw [h.integral_whole, divisor, mirror_term]

theorem rational_whole : IsRational (whole c) := fun k z => by
  have m := (continuous_const_smul k (T := Fin n → 𝔸)).measurable
  rw [whole, Measure.map_add _ _ m, Measure.map_add _ _ m, h.rational_tail k z, h.rational_middle k z, h.mirror.rational_tail k z]

theorem grows_whole : Grows (whole c) := fun r R p l => by
  simp only [gaussianMass, h.integral_whole, mul_add]
  exact add_le_add (add_le_add (h.grows_tail p l) (h.grows_middle p l)) (h.mirror.grows_tail p l)

theorem height_mirror (a) : height a c.mirror = height a c := by simp only [height, h.divisor_mirror, mirror_term]

theorem height_same {c'} (e : Same c c') (a) : height a c' = height a c := by simp only [height, h.divisor_same e]

end IsProper

structure HasHeight (a : ℕ) (c : Chain n) : Prop extends IsProper c where
  ne_zero : a ≠ 0
  summable : Summable fun j => divisor c (term n a j)

theorem IsGeneric.hasHeight [HasField n] (h : IsGeneric c) (z : a ≠ 0) : HasHeight a c := by
  refine ⟨h.proper, z, ?_⟩
  obtain ⟨s, u⟩ := h.proper.exists_tail_le (h.anomaly _)
  obtain ⟨t, v⟩ := h.proper.mirror.exists_tail_le (h.anomaly' _)
  have b {c : Chain n} {s t μ} (l : μ ≤ c.fwd.green s t) : ∃ C, ∀ R ≥ 1, ∫ x, spread R (bell n) x ∂μ ≤ C := ⟨_, fun R o =>
    have p := one_pos.trans_le o
    (integral_mono_measure l (ae_of_all _ (isTheta_bell.spread p).nonneg) (c.fwd.integrable ..)).trans
      ((integral_spread_bell_eq_heat (c.isTransform s t) p).trans_le (heat_inv_le_heat_one (c.isTransform s t).right o))⟩
  obtain ⟨A, u⟩ := b u
  obtain ⟨B, w⟩ := b (μ := middle c) le_rfl
  obtain ⟨C, v⟩ := b v
  refine (((summable_dyadic z).mul_left (factor n a)).mul_right (A + B + C + gaussianMass (whole c) 1)).of_nonneg_of_le (fun j => (isTheta_term a j).divisor_nonneg c) fun j => ?_
  have o : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ one_le_two
  have := factor_pos (n := n) z
  rw [h.proper.divisor_term, integral_term h.proper.integrates_whole, ← integral_spread_bell, h.proper.integral_whole]
  grw [u _ o, v _ o, w _ o, heat_inv_le_heat_one h.proper.integrates_whole o]

variable (n a) in
def cost : ℝ := 8 * exp π * 2 ^ (n + a) / factor n a

theorem cost_heightConstant_nonneg : 0 ≤ cost n a := div_nonneg (by positivity) factor_nonneg

namespace HasHeight
variable (h : HasHeight a c)
include h

protected theorem mirror : HasHeight a c.mirror := ⟨h.toIsProper.mirror, h.ne_zero, by simpa only [h.divisor_mirror, mirror_term] using h.summable⟩

theorem sum_le (s : Finset ℕ) : ∑ j ∈ s, ((2 ^ j : ℝ) ^ (n + a))⁻¹ * gaussianMass (whole c) (2 ^ j) ≤ height a c / factor n a := by
  have := factor_pos (n := n) h.ne_zero
  rw [le_div_iff₀ this, Finset.sum_mul]
  refine (Finset.sum_le_sum fun j _ => ?_).trans (h.summable.sum_le_tsum s fun j _ => (isTheta_term a j).divisor_nonneg c)
  rw [h.divisor_term, integral_term h.integrates_whole]
  grw [← gaussianMass_nonneg (whole c) (R := (2 ^ j)⁻¹) (by positivity), pow_add]; exact le_of_eq (by ring)

theorem abs_le_of_decay (m : μ ≤ whole c) {N : ℕ} (z : N ≠ 0) (p : 0 < R) (l : R ≤ 1) {f : (Fin n → 𝔸) → ℝ} {A : ℝ}
    (s : ∀ x, f x ≠ 0 → finite x ∈ lattice (Fin n) (N : ℚ)⁻¹) (b : ∀ x, (1 + R⁻¹ * ‖real x‖) ^ (n + a) * |f x| ≤ A) :
    |∫ x, f x ∂μ| ≤ cost n a * (N ^ (n + a) * A) * R * height a c := by
  have o : 0 ≤ A := le_trans (by positivity) (b 0)
  have q : (N : ℚ) ≠ 0 := mod_cast z
  have one : (1 : ℝ) ≤ N := mod_cast Nat.pos_of_ne_zero z
  set K := exp π * (2 * N) ^ (n + a) * A
  let φ (j : ℕ) := (K * ((2 ^ j : ℝ) ^ (n + a))⁻¹) • shrink N (widen (2 ^ j * R) (bell n))
  have v (j x) : φ j x = K * ((2 ^ j : ℝ) ^ (n + a))⁻¹ * widen (2 ^ j * R) (bell n) ((N : ℚ) • x) := by rw [← shrink_apply q]; rfl
  have pos (j x) : 0 ≤ φ j x := v j x ▸ mul_nonneg (by positivity) ((isTheta_bell.widen (by positivity)).nonneg _)
  have k (x) : ∃ j, |f x| ≤ φ j x := by
    obtain e | e := eq_or_ne (f x) 0
    · exact ⟨0, by simpa [e] using pos 0 x⟩
    have u : 0 ≤ R⁻¹ * ‖real x‖ := by positivity
    obtain ⟨j, j₁, j₂⟩ := exists_nat_pow_near (x := N * (1 + R⁻¹ * ‖real x‖)) (by nlinarith) one_lt_two
    refine ⟨j + 1, ?_⟩
    have t : (N : ℚ) • x ∈ box (2 ^ (j + 1) * R) 1 := ⟨by
      rw [map_smul, ← Rat.cast_smul_eq_qsmul ℝ, norm_smul, Rat.cast_natCast, Real.norm_natCast, ← inv_mul_le_iff₀' p]; linarith, by
      rw [map_smul, smul_mem_lattice_iff q, mul_one]; exact s x e⟩
    rw [v]; grw [← le_widen_bell (by positivity) t]
    rw [show K * ((2 ^ (j + 1) : ℝ) ^ (n + a))⁻¹ * exp (-π) = (2 * N) ^ (n + a) * A / (2 * 2 ^ j : ℝ) ^ (n + a) by rw [exp_neg, pow_succ']; simp [K, field],
      le_div_iff₀' (by positivity)]
    grw [j₁, ← b x, ← mul_assoc, mul_pow, mul_assoc]
  have := height_nonneg a c; have := cost_heightConstant_nonneg (n := n) (a := a)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.enorm_eq_ofReal_abs]
  grw [enorm_integral_le_lintegral_enorm, lintegral_mono' (g := fun x => ∑' j, .ofReal (φ j x)) m fun x =>
    have ⟨j, k⟩ := k x; ((Real.enorm_eq_ofReal_abs _).trans_le (ENNReal.ofReal_le_ofReal k)).trans (ENNReal.le_tsum (f := fun j => .ofReal (φ j x)) j)]
  rw [lintegral_tsum fun j => (φ j).continuous.measurable.ennreal_ofReal.aemeasurable]
  refine ENNReal.summable.tsum_le_of_sum_le fun t => ?_
  simp only [← fun j => ofReal_integral_eq_lintegral_ofReal (h.integrates_whole (φ j)) (ae_of_all _ (pos j))]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => integral_nonneg (pos j)]
  refine ENNReal.ofReal_le_ofReal ((?_ : _ ≤ _).trans ((mul_le_mul_of_nonneg_left (h.sum_le t) (by positivity : 0 ≤ 8 * R * K)).trans_eq (by simp only [K, cost]; ring)))
  rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
  simp only [φ, Test.smul_apply, smul_eq_mul]
  rw [integral_const_mul, h.rational_whole.integral_shrink q, ← gaussianMass]
  grw [h.grows_whole (r := 2 ^ j * R) (R := 2 ^ j) (by positivity) (mul_le_of_le_one_right (by positivity) l)]
  exact le_of_eq (by field_simp)

theorem abs_widen_le (m : μ ≤ whole c) (p : 0 < R) (l : R ≤ 1) (φ : Test (Fin n) ℝ) : |∫ x, widen R φ x ∂μ| ≤ cost n a * φ.gauge (n + a) * R * height a c :=
  h.abs_le_of_decay m φ.level_ne_zero p l (fun x e => φ.hasLevel.support (x := vec _ (finite x)) (widen_apply p.ne' φ x ▸ e)) fun x => by
    simpa [widen_apply p.ne', norm_smul, abs_of_pos p] using φ.le_seminorm (n + a) (vec (R⁻¹ • real x) (finite x))

theorem abs_sub_tail_le (l : 1 ≤ R) (φ : Test (Fin n) ℝ) :
    |divisor c (spread R φ) - ∫ x, spread R φ x ∂tail c| ≤ 2 * cost n a * φ.sobolev (n + a) * height a c / R := by
  have p := one_pos.trans_le l
  have := height_nonneg a c; have := cost_heightConstant_nonneg (n := n) (a := a)
  have b {μ} (m : μ ≤ whole c.mirror) := h.mirror.abs_widen_le m (inv_pos.2 p) (inv_le_one_of_one_le₀ l) (Test.mirror φ)
  rw [divisor, add_assoc, add_sub_cancel_left, ← (isTransform_middle c).eq', mirror_spread p]
  grw [abs_add_le, b middle_le_whole, b tail_le_whole, h.height_mirror, show (Test.mirror φ).gauge (n + a) ≤ φ.sobolev (n + a) from le_max_right ..]
  exact le_of_eq (by ring)

theorem abs_divisor_le (φ : Test (Fin n) ℝ) : |divisor c φ| ≤ 3 * cost n a * φ.sobolev (n + a) * height a c := by
  have := height_nonneg a c; have := cost_heightConstant_nonneg (n := n) (a := a)
  have u := h.abs_sub_tail_le le_rfl φ
  have v := h.abs_widen_le tail_le_whole one_pos le_rfl φ
  grw [widen_one, show φ.gauge (n + a) ≤ φ.sobolev (n + a) from le_max_left ..] at v
  rw [spread_one] at u; linarith [abs_sub_abs_le_abs_sub (divisor c φ) (∫ x, φ x ∂tail c)]

end HasHeight

theorem exists_act_le (g : GL (Fin n) 𝔸) : ∃ m : ℕ, ∀ μ, Integrates μ → IsRational μ → ∀ R > 0, ∫ x, (g • widen R (bell n)) x ∂μ ≤ gaussianMass μ (2 ^ m * R) := by
  obtain ⟨N, z, l⟩ := (divisible_ne_zero.and (eventually_all.2 fun i => eventually_all.2 fun j => eventually_mem_multiples (g.1 i j).2)).exists
  obtain ⟨m, b⟩ := pow_unbounded_of_one_lt (N * ‖realMap g.1‖) one_lt_two
  have q : (N : ℚ) ≠ 0 := mod_cast z
  refine ⟨m, fun μ i r R p => ?_⟩
  have P : 0 < 2 ^ m * R := by positivity
  rw [gaussianMass, ← r.integral_shrink q (widen (2 ^ m * R) _)]
  refine integral_mono (i _) (i _) ((mulEquiv g).surjective.forall.2 fun x => ?_)
  change (g • widen R (bell n)) (g.1.mulVec x) ≤ shrink N (widen (2 ^ m * R) (bell n)) (g.1.mulVec x)
  rw [Test.act_apply, inv_mulVec_mulVec, shrink_apply q, widen_apply p.ne', bell_apply]
  split_ifs with k
  swap; · exact (isTheta_bell.widen P).nonneg _
  have u : finite ((N : ℚ) • g.1.mulVec x) ∈ lattice (Fin n) 1 := by rw [map_smul, smul_mem_lattice_iff q, finite_mulVec]; exact mulVec_mem_lattice l k
  rw [widen_apply P.ne', bell_apply, ite_eq_left_of_eq_true _ _ (eq_true (by exact u)), neg_mul, neg_mul]; gcongr
  rw [real_vec, real_vec, map_smul, ← Rat.cast_smul_eq_qsmul ℝ, real_mulVec]
  simp only [norm_smul, norm_inv, norm_of_nonneg p.le, norm_of_nonneg P.le, Rat.cast_natCast, Real.norm_natCast]
  grw [(realMap g.1).le_opNorm, ← mul_assoc (N : ℝ), b]; exact le_of_eq (by field_simp)

theorem exists_sum_act_le (a) (g : GL (Fin n) 𝔸) : ∃ C, ∀ c : Chain n, HasHeight a c → ∀ s : Finset ℕ, ∑ j ∈ s, ∫ x, (g • term n a j) x ∂whole c ≤ C * height a c := by
  obtain ⟨m, b⟩ := exists_act_le g
  set S := ∑' j : ℕ, ((2 ^ j : ℝ) ^ a)⁻¹
  refine ⟨(2 ^ m) ^ (n + a) * (1 + S), fun c h s => ?_⟩
  have f := factor_pos (n := n) h.ne_zero
  let T (j : ℕ) := ((2 ^ j : ℝ) ^ (n + a))⁻¹ * gaussianMass (whole c) (2 ^ j)
  have k (j) : ∫ x, (g • term n a j) x ∂whole c ≤ factor n a * (2 ^ m) ^ (n + a) * (T (m + j) + ((2 ^ j : ℝ) ^ a)⁻¹ * T m) := by
    have i := h.integrates_whole.map_mulVec g⁻¹
    have b (R p) : gaussianMass ((whole c).map (g⁻¹.1.mulVec ·)) R ≤ gaussianMass (whole c) (2 ^ m * R) :=
      ((integral_map_mulVec g⁻¹ _).trans (by rw [inv_inv])).trans_le (b _ h.integrates_whole h.rational_whole R p)
    rw [← inv_inv g, ← integral_map_mulVec, integral_term i]
    grw [heat_inv_le_heat_one i (one_le_pow₀ one_le_two), b 1 one_pos, b (2 ^ j) (by positivity)]
    simp only [T, mul_one, pow_add, mul_pow]; exact le_of_eq (by field_simp)
  have u : ∑ j ∈ s, T (m + j) ≤ height a c / factor n a := by simpa [T] using h.sum_le (s.map (addLeftEmbedding m))
  have v : T m ≤ height a c / factor n a := by simpa [T] using h.sum_le {m}
  have w : ∑ j ∈ s, ((2 ^ j : ℝ) ^ a)⁻¹ ≤ S := (summable_dyadic h.ne_zero).sum_le_tsum s fun _ _ => by positivity
  have := height_nonneg a c
  grw [Finset.sum_le_sum fun j _ => k j, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, u, v, w]
  exact le_of_eq (by field_simp)

theorem exists_height_smul_le (a) (g : GL (Fin n) 𝔸) : ∃ C, ∀ c : Chain n, HasHeight a c → HasHeight a (g • c) ∧ height a (g • c) ≤ C * height a c := by
  obtain ⟨A, u⟩ := exists_sum_act_le a g⁻¹
  obtain ⟨B, v⟩ := exists_sum_act_le a (dualGL g⁻¹)
  refine ⟨A + absDet g⁻¹ * B, fun c h => ?_⟩
  have p := absDet_pos g⁻¹
  have b {μ} (m : μ ≤ whole c) (g : GL (Fin n) 𝔸) (j) := integral_mono_measure m (ae_of_all _ ((isTheta_term a j).act g).nonneg) (h.integrates_whole _)
  have k (j) : divisor (g • c) (term n a j) ≤ (∫ x, (g⁻¹ • term n a j) x ∂whole c) + absDet g⁻¹ * ∫ x, (dualGL g⁻¹ • term n a j) x ∂whole c := by
    rw [← divisor_act _ g⁻¹, inv_smul_smul, divisor, h.integral_whole, Test.mirror_act, mirror_term]
    exact add_le_add (le_add_of_nonneg_right (integral_nonneg ((isTheta_term a j).act _).nonneg))
      ((integral_const_mul _ _).trans_le (mul_le_mul_of_nonneg_left (b mirror_le_whole _ j) p.le))
  have k (s : Finset ℕ) : ∑ j ∈ s, divisor (g • c) (term n a j) ≤ (A + absDet g⁻¹ * B) * height a c := by
    grw [Finset.sum_le_sum fun j _ => k j, Finset.sum_add_distrib, ← Finset.mul_sum, u c h, v c h]; exact le_of_eq (by ring)
  have s := summable_of_sum_le (fun j => (isTheta_term a j).divisor_nonneg (g • c)) k
  exact ⟨⟨h.smul g, h.ne_zero, s⟩, s.tsum_le_of_sum_le k⟩

end FormsAsCovers.Blur.Hodge
