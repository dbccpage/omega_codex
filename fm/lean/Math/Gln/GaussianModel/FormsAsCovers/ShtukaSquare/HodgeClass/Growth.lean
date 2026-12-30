import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.ChainDecomposition
import Gln.GaussianModel.FormsAsCovers.ShtukaSquare.HodgeClass.Theta

noncomputable section
namespace FormsAsCovers.Blur.Hodge
open Grand Chain 𝔸 MeasureTheory Set Filter Topology Real
variable {n : ℕ} {c : Chain n} {μ : Measure (Fin n → 𝔸)} {H : AddSubgroup (Fin n → 𝔸)} {r R : ℝ}

theorem measurableSet_box (R q) : MeasurableSet (box R q : Set (Fin n → 𝔸)) := (isCompact_box R q).measurableSet

theorem box_mono (h : r ≤ R) (q) : (box r q : Set (Fin n → 𝔸)) ⊆ box R q := fun _ m => ⟨m.1.trans h, m.2⟩

theorem IsRational.box_eq (h : IsRational μ) {k : ℚ} (p : 0 < k) (R : ℝ) (q : ℚ) : μ (box (k * R) (k * q)) = μ (box R q) := by
  have o : (0 : ℝ) < k := mod_cast p
  conv_lhs => rw [← h k p.ne', Measure.map_apply (continuous_const_smul k).measurable (measurableSet_box ..)]
  congr 1; ext x
  simp only [box, mem_preimage, mem_ofPred_eq, map_smul, smul_mem_lattice_iff p.ne', inv_mul_cancel_left₀ p.ne']
  rw [← Rat.cast_smul_eq_qsmul ℝ, norm_smul, norm_of_nonneg o.le, mul_le_mul_iff_right₀ o]

theorem measure_add_of_map {u} (h : μ.map (u + ·) = μ) (E) : μ ((u + ·) ⁻¹' E) = μ E := by
  conv_rhs => rw [← h, (measurableEmbedding_addLeft u).map_apply]

def gaussianMass (μ : Measure (Fin n → 𝔸)) (R : ℝ) : ℝ := ∫ x, widen R (bell n) x ∂μ

theorem gaussianMass_nonneg (μ : Measure (Fin n → 𝔸)) (p : 0 < R) : 0 ≤ gaussianMass μ R := integral_nonneg (isTheta_bell.widen p).nonneg

def Grows (μ : Measure (Fin n → 𝔸)) : Prop := ∀ ⦃r R : ℝ⦄, 0 < r → r ≤ R → gaussianMass μ r ≤ 8 * r / R * gaussianMass μ R

theorem level_set (p : 0 < R) {t : ℝ} (a : 0 < t) (b : t < 1) : {x | t ≤ widen R (bell n) x} = box (R * √(-log t / π)) 1 := by
  ext x
  simp only [mem_ofPred_eq, widen_bell p.ne', box]
  split_ifs with m
  · rw [and_iff_left m, ← inv_mul_le_iff₀ p, le_sqrt (by positivity) (div_pos (neg_pos.2 (log_neg a b)) pi_pos).le, le_div_iff₀ pi_pos,
      ← log_le_iff_le_exp a, norm_smul, norm_of_nonneg (inv_pos.2 p).le]
    constructor <;> intro <;> linarith
  · simp [m, a]

theorem Grows.of_dyadic (i : Integrates μ) (h : ∀ r > 0, ∀ j : ℕ, 2 ^ j * μ (box r 1) ≤ μ (box (2 ^ (j + 1) * r) 1)) : Grows μ := fun r R p l => by
  have P := p.trans_le l
  have b {t} (o : 0 < t) : μ (box (r * t) 1) ≤ .ofReal (8 * r / R) * μ (box (R * t) 1) := by
    obtain k | k := le_total R (2 * r)
    · exact le_mul_of_one_le_of_le (ENNReal.one_le_ofReal.2 ((one_le_div P).2 (by linarith))) (measure_mono (box_mono (by gcongr) _))
    obtain ⟨j, a, b⟩ := exists_nat_pow_near ((one_le_div (by positivity)).2 k) one_lt_two
    rw [le_div_iff₀ (by positivity)] at a; rw [div_lt_iff₀ (by positivity), pow_succ] at b
    grw [← measure_mono (box_mono (r := 2 ^ (j + 1) * (r * t)) (R := R * t) (by rw [pow_succ]; nlinarith) 1), ← h _ (mul_pos p o), ← mul_assoc]
    refine le_mul_of_one_le_left' ?_
    rw [show (2 : ENNReal) ^ j = .ofReal (2 ^ j) by simp, ← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal, div_mul_eq_mul_div, one_le_div P]
    nlinarith
  have e {R} (p : 0 < R) : .ofReal (gaussianMass μ R) = ∫⁻ t in Ioi 0, μ {x | t ≤ widen R (bell n) x} := by
    have z := ae_of_all μ (isTheta_bell.widen p).nonneg
    rw [gaussianMass, ofReal_integral_eq_lintegral_ofReal (i _) z, lintegral_eq_lintegral_meas_le μ z (i _).aemeasurable]
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (gaussianMass_nonneg μ P)), ENNReal.ofReal_mul (by positivity), e p, e P,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono_ae' measurableSet_Ioi ((Measure.ae_ne volume 1).mono fun t z o => ?_)
  obtain k | k := z.lt_or_gt
  · rw [level_set p o k, level_set P o k]; exact b (sqrt_pos.2 (div_pos (neg_pos.2 (log_neg o k)) pi_pos))
  have u (x) : widen r (bell n) x < t := k.trans_le' <| by
    rw [widen_apply p.ne', bell_apply]; split_ifs
    · rw [exp_le_one_iff, neg_mul, neg_nonpos]; positivity
    · exact zero_le_one
  simp [fun x => (u x).not_ge]

theorem doubling {f : ℝ → ENNReal} (h : ∀ r > 0, 2 * f r ≤ f (2 * r)) (p : 0 < r) (j : ℕ) : 2 ^ j * f r ≤ f (2 ^ j * r) := by
  induction j with
  | zero => simp
  | succ j k => grw [pow_succ', pow_succ', mul_assoc, mul_assoc, k]; exact h _ (by positivity)

theorem Grows.of_double (i : Integrates μ) (h : ∀ r > 0, 2 * μ (box r 1) ≤ μ (box (2 * r) 1)) : Grows μ := .of_dyadic i fun r p j =>
  (doubling (f := fun r => μ (box r 1)) h p j).trans (measure_mono (box_mono (by gcongr <;> simp) _))

theorem Grows.of_line (i : Integrates μ) (l : HasRealLine H ∨ IsRational μ ∧ HasLineAt 2 H) (e : ∀ u ∈ H, μ.map (u + ·) = μ) : Grows μ := by
  obtain ⟨u, z, m⟩ | ⟨q, l⟩ := l
  · set B : ℝ → Set (Fin n → 𝔸) := fun r => {x | ‖real x‖ < r ∧ finite x ∈ lattice (Fin n) 1}
    have o (r) : IsOpen (B r) := (isOpen_lt continuous_real.norm continuous_const).inter ((isOpen_lattice one_ne_zero).preimage continuous_finite)
    have d (r) (p : r > 0) : 2 * μ (B r) ≤ μ (B (2 * r)) := by
      obtain ⟨v, m, k⟩ : ∃ v, vec v 0 ∈ H ∧ ‖v‖ = r := ⟨_, m (r / ‖u‖), by simp [norm_smul, z, p.le]⟩
      have s {v : Euc (Fin n)} (k : ‖v‖ = r) : (vec v 0 + ·) ⁻¹' B r ⊆ B (2 * r) := fun x ⟨a, b⟩ => by
        simp only [map_add, real_vec, finite_vec, zero_add] at a b
        exact ⟨by linarith [norm_le_add_norm_add' v (real x)], b⟩
      rw [two_mul]; nth_rw 1 [← measure_add_of_map (e _ m)]; rw [← measure_add_of_map (e _ (neg_mem m)) (B r), ← vec_neg, neg_zero, ← measure_union]
      · exact measure_mono (union_subset (s k) (s (by simpa)))
      · refine disjoint_left.2 fun x ⟨a, _⟩ ⟨b, _⟩ => ?_
        simp only [map_add, real_vec] at a b
        have := norm_sub_le (v + real x) (-v + real x)
        rw [add_sub_add_right_eq_sub, sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_ofNat] at this; linarith
      · exact measurable_const_add _ (o r).measurableSet
    refine .of_dyadic i fun r p j => ?_
    grw [measure_mono (show box r 1 ⊆ B (2 * r) from fun x m => ⟨by linarith [m.1], m.2⟩), doubling (f := fun r => μ (B r)) d (by positivity), pow_succ, mul_assoc]
    exact measure_mono fun x m => ⟨m.1.le, m.2⟩
  obtain ⟨y, a, b, m⟩ := (hasLineAt_iff Nat.prime_two).1 l
  have a : y ∈ lattice (Fin n) 1 := by simpa using a 1 (by simp)
  have s : lattice (Fin n) 2 ≤ lattice (Fin n) 1 := lattice_le 2 (by simp)
  refine .of_double i fun r _ => ?_
  rw [← q.box_eq two_pos r 1, two_mul, mul_one, Rat.cast_ofNat]; nth_rw 1 [← measure_add_of_map (e _ (m 1))]
  rw [one_smul, ← measure_union (disjoint_left.2 fun x u v => b (by simpa using sub_mem u.2 v.2)) (measurableSet_box ..)]
  exact measure_mono (union_subset (fun x u => ⟨by simpa using u.1, by simpa using sub_mem (s u.2) a⟩) fun x u => ⟨u.1, s u.2⟩)

theorem Grows.of_realLine (i : Integrates μ) {u : Euc (Fin n)} (z : u ≠ 0) (e : ∀ a : ℝ, μ.map (vec (a • u) 0 + ·) = μ) : Grows μ :=
  .of_line (H := (AddMonoidHom.mk' (fun a : ℝ => vec (a • u) 0) fun a b => by simp [add_smul, ← vec_add]).range) i (.inl ⟨u, z, fun a => ⟨a, rfl⟩⟩) fun _ ⟨a, k⟩ => k ▸ e a

theorem Grows.of_group (i : Integrates μ) (k : IsClosed (H : Set (Fin n → 𝔸))) (a : ∀ᵐ x ∂μ, x ∈ H) (e : ∀ u ∈ H, μ.map (u + ·) = μ) :
    Grows (μ.restrict {x | real x ≠ 0}) := .of_double (fun φ => (i φ).restrict) fun r p => by
  have := i.finite
  have s {r} (p : 0 < r) : μ.restrict {x | real x ≠ 0} (box r 1) + μ (box 0 1) = μ (box r 1) := by
    rw [Measure.restrict_apply' measurableSet_off, ← measure_inter_add_sdiff (box r 1) measurableSet_off]; congr 2; ext x
    by_cases z : real x = 0 <;> simp [box, z, p.le]
  obtain ⟨u, m, l⟩ := ((isCompact_box r 1).inter_right k).exists_isMaxOn ⟨0, by simp [box, p.le]⟩ continuous_real.norm.continuousOn
  have t {u : Fin n → 𝔸} (m : u ∈ box r 1) : (u + ·) ⁻¹' box r 1 ⊆ box (2 * r) 1 := fun x ⟨a, b⟩ => by
    simp only [map_add] at a b
    exact ⟨by linarith [norm_le_add_norm_add' (real u) (real x), m.1], by simpa using sub_mem b m.2⟩
  have d := measure_union_add_inter (μ := μ) ((u + ·) ⁻¹' box r 1) (measurable_const_add (-u) (measurableSet_box r 1))
  rw [measure_add_of_map (e _ m.2), measure_add_of_map (e _ (H.neg_mem m.2))] at d
  have d : μ (box r 1) + μ (box r 1) ≤ μ (box (2 * r) 1) + μ (box 0 1) := by
    refine d ▸ add_le_add (measure_mono (union_subset (t m.1) (t (by simpa [box] using m.1)))) (measure_mono_ae (a.mono fun x h ⟨v, w⟩ => ⟨?_, (t m.1 v).2⟩))
    have v : ‖real (u + x)‖ ≤ ‖real u‖ := l ⟨v, H.add_mem m.2 h⟩
    have w : ‖real (-u + x)‖ ≤ ‖real u‖ := l ⟨w, H.add_mem (H.neg_mem m.2) h⟩
    rw [map_add] at v; rw [neg_add_eq_sub, map_sub, norm_sub_rev] at w
    have := parallelogram_law_with_norm ℝ (real u) (real x)
    nlinarith [norm_nonneg (real u + real x), norm_nonneg (real u - real x), norm_nonneg (real x)]
  rw [← s p, ← s (mul_pos two_pos p), add_add_add_comm, add_assoc _ (μ _), ← two_mul] at d
  exact (ENNReal.add_le_add_iff_right (by simp [(isCompact_box 0 1).measure_ne_top])).1 d

theorem heat_restrict_eq_sub (i : Integrates μ) (p : 0 < R) : gaussianMass (μ.restrict {x | real x ≠ 0}) R = gaussianMass μ R - μ.real (box 0 1) := by
  rw [gaussianMass, gaussianMass, ← integral_add_compl measurableSet_off (i _), ← integral_indicator measurableSet_off.compl, ← integral_indicator_one (measurableSet_box 0 1),
    eq_sub_iff_add_eq]
  congr 2 with x
  by_cases z : real x = 0 <;> by_cases m : finite x ∈ lattice (Fin n) 1 <;> simp [indicator, mem_box_zero, z, m, widen_bell p.ne']

theorem grows_green (z : c.z = 0) {a b} (l : a ≤ b) (B : c.Atomic b) : Grows ((c.fwd.green a b).restrict {x | real x ≠ 0}) := fun r R p k => by
  have A := B.mono l
  have m := (c.timed 1).mono.monotoneOn A B l
  have i (φ) := c.intervalIntegrable_mass 1 (B.time_mem 1) m φ
  have e {R} (p : 0 < R) : gaussianMass ((c.fwd.green a b).restrict {x | real x ≠ 0}) R = ∫ t in c.time 1 a..c.time 1 b, (c.mass 1 t (widen R (bell n)) - 1) := by
    rw [heat_restrict_eq_sub (c.fwd.integrates a b) p, intervalIntegral.integral_sub (i _) intervalIntegrable_const, c.integral_mass 1 (B.time_mem 1) m,
      A.radius_time 1, B.radius_time 1, c.upto_sub l, intervalIntegral.integral_const, (c.beginsSharp z).time_sub 1 B l]; simp [gaussianMass]
  rw [e p, e (p.trans_le k), ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on m ((i _).sub intervalIntegrable_const) (((i _).sub intervalIntegrable_const).const_mul _) fun t o => ?_
  have T := c.isLowerSet_times 1 o.2 (B.time_mem 1)
  have := Grows.of_group (c.integrable 1 t) (c.isClosed_group 1 t) (c.ae_mem_group 1 z t) (fun _ => c.map_add_measure 1 z) p k
  rwa [heat_restrict_eq_sub (c.integrable 1 t) p, heat_restrict_eq_sub (c.integrable 1 t) (p.trans_le k), ← Nat.cast_one (R := ℚ), ← c.measure_box 1 z T, c.measure_zeroAtom 1 T] at this

theorem IsProper.grows_middle (h : IsProper c) : Grows (middle c) :=
  .of_line (isTransform_middle c).left (c.hasLine_core.imp_right fun l => ⟨h.rational_middle, l 2 Nat.prime_two⟩) fun _ => h.map_add_middle

theorem IsProper.integral_tail_le (h : IsProper c) {φ : Test (Fin n) ℝ} (p : ∀ x, 0 ≤ φ x) {K} (o : 0 ≤ K)
    (k : ∀ a b, a ≤ b → c.Atomic b → ∫ x in {x | real x ≠ 0}, φ x ∂c.fwd.green a b ≤ K) : ∫ x, φ x ∂tail c ≤ K := by
  rw [← ENNReal.ofReal_le_ofReal_iff o, ofReal_integral_eq_lintegral_ofReal (h.integrates φ) (ae_of_all _ p), tail, ← lintegral_indicator measurableSet_off]
  refine le_of_tendsto (c.fwd.tendsto_lintegral_early _ _) ((eventually_lt_atBot (edge c)).mono fun a l => ?_)
  rw [lintegral_indicator measurableSet_off, ← ofReal_integral_eq_lintegral_ofReal (c.fwd.integrable φ ..).restrict (ae_of_all _ p), ENNReal.ofReal_le_ofReal_iff o]
  have t : Tendsto (fun b => K + (c.upto (edge c) φ - c.upto b φ)) (𝓝[<] edge c) (𝓝 K) :=
    ((continuous_const.add (continuous_const.sub (c.continuous_upto φ))).tendsto' _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto t (eventually_of_mem (Ioo_mem_nhdsLT l) fun b m => ?_)
  rw [← c.fwd.add m.1.le m.2.le, Measure.restrict_add, integral_add_measure (c.fwd.integrable φ ..).restrict (c.fwd.integrable φ ..).restrict, c.upto_sub m.2.le]
  exact add_le_add (k a b m.1.le (h.atomic_iff.2 m.2)) (setIntegral_le_integral (c.fwd.integrable φ ..) (ae_of_all _ p))

theorem IsProper.le_tail (h : IsProper c) {b} (B : c.Atomic b) (a) : (c.fwd.green a b).restrict {x | real x ≠ 0} ≤ tail c :=
  Measure.restrict_mono le_rfl (c.fwd.green_le_early (h.atomic_iff.1 B).le)

theorem IsProper.grows_tail (h : IsProper c) : Grows (tail c) := fun r R p l => by
  have P := p.trans_le l
  refine h.integral_tail_le (isTheta_bell.widen p).nonneg (mul_nonneg (by positivity) (gaussianMass_nonneg _ P)) fun a b k B => (grows_green h.sharp k B p l).trans ?_
  gcongr
  exact integral_mono_measure (h.le_tail B a) (ae_of_all _ (isTheta_bell.widen P).nonneg) (h.integrates _)

end FormsAsCovers.Blur.Hodge
