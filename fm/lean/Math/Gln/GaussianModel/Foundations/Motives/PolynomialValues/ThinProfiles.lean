import Gln.GaussianModel.Foundations.Motives.PolynomialValues.Jets

noncomputable section
namespace GaussianFoundations.Motives
open Filter Topology MeasureTheory Places Set Values Sheaf
open Integers (placesOver)
open Rules (IsOpenProfile mass comass Within)
open scoped ENNReal
variable {Z : Flow} {φ ψ f : Z → ℝ} {ξ ε η d : ℝ}

theorem Values.exists_inner (o : IsOpenProfile ψ) (p : 0 < η) : ∃ f, IsProfile f ∧ Continuous f ∧ mass ψ - η < mass f ∧
    ∀ᶠ κ in 𝓝[>] 0, ∀ u z : Z, 0 < f u → dist z 1 ≤ κ → f u + κ ≤ ψ (z * u⁻¹) := by
  obtain ⟨φ, h, m, -⟩ := o.exists_within p
  have c : Continuous fun u => φ u⁻¹ := h.2.comp continuous_inv
  refine ⟨_, .of_continuous c (h.1.3.comp_homeomorph (.inv Z)) fun _ => h.1.1 _, c, m.trans_eq (integral_inv_eq_self φ _).symm, ?_⟩
  have k := h.1.3.eventually_forall_of_forall_eventually (x₀ := ((0 : ℝ), (1 : Z))) (P := fun x u => φ u + x.1 ≤ ψ (x.2 * u)) fun u m => by
    obtain ⟨a, l, r⟩ := exists_between (h.3 u m)
    have := h.2
    filter_upwards [(Continuous.tendsto' (f := fun x : (ℝ × Z) × Z => x.1.2 * x.2) (by fun_prop) ((0, 1), u) u (by simp)).eventually (o.2 u a r),
      (Continuous.tendsto' (f := fun x : (ℝ × Z) × Z => φ x.2 + x.1.1) (by fun_prop) ((0, 1), u) (φ u) (by simp)).eventually_le_const l]
      with x r l using l.trans r.le
  obtain ⟨r, q, k⟩ := Metric.eventually_nhds_iff.1 k
  filter_upwards [Ioo_mem_nhdsGT q] with κ m u z p l
  exact @k (κ, z) (max_lt (by simpa [abs_of_pos m.1] using m.2) (l.trans_lt m.2)) _ (subset_tsupport _ p.ne')

variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {w : ℕ} {ι : Type} [Fintype ι]

namespace Curve

theorem Profiles.exists_inner {C : Curve D Z} {ψ : ι → Z → ℝ} (h : C.Profiles ψ) (p : 0 < η) : ∃ f, IsProfile f ∧ Continuous f ∧
    ∑ i, mass (ψ i) - η < mass f ∧ ∃ κ > 0, ∀ u : Z, 0 < f u → ∃ i, ∀ z, dist z 1 ≤ κ → f u + κ ≤ ψ i (z * u⁻¹) := by
  obtain ⟨e, q, l⟩ := exists_pos_mul_lt p (Fintype.card ι)
  choose f o c m k using fun i => Values.exists_inner (h.1 i) q
  obtain ⟨κ, k, (q : 0 < κ)⟩ := ((eventually_all.2 k).and self_mem_nhdsWithin).exists
  refine ⟨∑ i, f i, .sum fun i _ => o i, by rw [Finset.sum_fn]; fun_prop, ?_, κ, q, fun u p => ?_⟩
  · have := Finset.sum_le_sum (s := .univ) fun i _ => (m i).le
    simp only [mass, Finset.sum_apply, integral_finsetSum _ fun i _ => (o i).2, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ] at this ⊢
    linarith
  rw [Finset.sum_apply] at p ⊢
  obtain ⟨i, m, p⟩ := (Finset.sum_pos_iff_of_nonneg fun i _ => (o i).1 u).1 p
  have pos {i} (p : 0 < f i u) := (add_pos p q).trans_le (k i u 1 p (by simpa using q.le))
  rw [Finset.sum_eq_single_of_mem i m fun j _ n => le_antisymm (not_lt.1 fun r => n (h.3 (pos r) (pos p))) ((o j).1 u)]
  exact ⟨i, fun z => k i u z p⟩

variable (C : Curve D Z)

theorem exists_within (o : IsOpenProfile ψ) (p : 0 < η) : ∃ φ, Within φ ψ ∧ C.energy φ ≠ ∞ ∧ mass ψ - η < mass φ := by
  obtain ⟨χ, h, m, -⟩ := o.exists_within (half_pos p)
  obtain ⟨e, q, l⟩ := exists_pos_mul_lt (half_pos p) (volume.real (tsupport χ))
  obtain ⟨φ, o, c, f, k⟩ := C.exists_smooth h.isOpen h.2 q
  refine ⟨φ, ⟨o.profile, c, fun z m => (k z).2.trans_lt (h.3 z (closure_mono (s := Function.support φ) (t := Function.support χ) (fun z n e => n (le_antisymm (e ▸ (k z).2) (o.1 z))) m))⟩, f, ?_⟩
  have i := IsProfile.const (isClosed_tsupport χ).measurableSet h.1.3.isBounded q.le
  have := Rules.mass_mono h.1 (o.profile.add i) fun z => by
    by_cases m : z ∈ tsupport χ
    · simpa [m] using (k z).1
    · simpa [m, image_eq_zero_of_notMem_tsupport m] using o.1 z
  rw [Rules.mass_add o.profile i, mass.eq_1 (indicator _ _), integral_indicator_const _ (isClosed_tsupport χ).measurableSet, smul_eq_mul] at this
  linarith

structure IsPoint (ε : ℝ) (α : Z → ℝ) : Prop where
  probe : C.IsLocalizedTestProfile (-ε / 2) ε fun _ : Unit => α
  near {z} : 0 < α z → dist z 1 ≤ ε

theorem eventually_isPoint (o : IsOpenProfile φ) (f : C.energy φ ≠ ∞) (m : 0 < mass φ) (h : ε ∈ Ioc 0 (1 / 4))
    (near : ∀ z, 0 < φ z → dist z 1 ≤ ε / 2) : ∀ᶠ c : ℝ in 𝓝[>] 0, C.IsPoint ε (c • φ) := by
  obtain ⟨B, b⟩ := o.3
  have t (B : ℝ) {a : ℝ} (p : 0 < a) : ∀ᶠ c : ℝ in 𝓝[>] 0, c * B ≤ a :=
    nhdsWithin_le_nhds ((tendsto_id.mul_const B).eventually_le_const (by simpa))
  filter_upwards [self_mem_nhdsWithin, t B h.1, t (C.energy φ).toReal (mul_pos (mul_pos h.1 m) (Real.exp_pos (-ε / 2)))] with c (p : 0 < c) l l'
  have n {z} (q : 0 < (c • φ) z) := near z (pos_of_mul_pos_right q p.le)
  refine ⟨⟨⟨fun _ => o.smul p.le, fun _ => by rw [C.energy_const_smul o p]; finiteness, by simp⟩, h.2, by simp [p, m], fun {_ z} q => ?_,
    fun _ z => (mul_le_mul_of_nonneg_left (b ⟨z, rfl⟩) p.le).trans l, ?_⟩, fun q => by linarith [n q, h.1]⟩
  · have := abs_le.1 ((Z.abs_pos_sub_le z 1).trans (n q))
    rw [Z.pos_one] at this; constructor <;> linarith
  · simp only [Finset.univ_unique, Finset.sum_singleton, C.energy_const_smul o p, ENNReal.toReal_ofReal_mul _ _ (sq_nonneg c), Rules.mass_smul]
    nlinarith

theorem exists_points (h : ε ∈ Ioc 0 (1 / 4)) : ∃ α β, C.IsPoint ε α ∧ C.IsPoint ε β ∧ Continuous α ∧ Within β α ∧ mass α ≤ 2 * mass β := by
  have o : IsOpenProfile (constIndicatorProfile 1 (Metric.ball (1 : Z) (ε / 2))) := Local.isOpenProfile_constIndicatorProfile_Icc zero_le_one Metric.isOpen_ball fun z m =>
    abs_le.1 (by simpa using (Z.abs_pos_sub_le z 1).trans (le_of_lt m) : |Z.pos z| ≤ ε / 2)
  have m : 0 < mass (constIndicatorProfile 1 (Metric.ball (1 : Z) (ε / 2))) := by
    simpa [mass, constIndicatorProfile, Metric.isOpen_ball.measurableSet, integral_indicator] using!
      ENNReal.toReal_pos (Metric.measure_ball_pos volume (1 : Z) (half_pos h.1)).ne' measure_ball_lt_top.ne
  obtain ⟨α, a, e, m⟩ := C.exists_within o m
  rw [sub_self] at m
  obtain ⟨β, b, f, n⟩ := C.exists_within a.isOpen (half_pos m)
  have near z (p : 0 < α z) : dist z 1 ≤ ε / 2 := le_of_lt (mem_of_indicator_ne_zero (s := Metric.ball 1 (ε / 2)) (f := fun _ => (1 : ℝ)) (p.trans_le (a.le o z)).ne')
  obtain ⟨c, ⟨x, y⟩, (p : 0 < c)⟩ := (((C.eventually_isPoint a.isOpen e m h near).and
    (C.eventually_isPoint b.isOpen f (by linarith) h fun z p => near z (p.trans_le (b.le a.isOpen z)))).and self_mem_nhdsWithin).exists
  exact ⟨_, _, x, y, a.2.const_smul c, ⟨b.1.smul p.le, b.2.const_smul c, fun z m =>
    mul_lt_mul_of_pos_left (b.3 z (tsupport_smul_subset_right (fun _ => c) β m)) p⟩, by simp only [Rules.mass_smul]; nlinarith⟩

theorem integrable_frob (o : IsProfile f) (c : Continuous f) (u : Z) (p) : Integrable (fun v => f (u * C.frob (p, v))) (placesOver D p) :=
  have ⟨B, b⟩ := o.3.exists_bound_of_continuous c
  .of_bound (c.measurable.comp ((C.measurable_frob.comp measurable_prodMk_left).const_mul u)).aestronglyMeasurable B (.of_forall fun _ => b _)

theorem eventually_primes (o : IsProfile f) (c : Continuous f) (l : d < mass f) : ∀ᶠ t in atTop, ∃ P : Finset Nat.Primes,
    (∀ p ∈ P, p ∈ C.good ∧ ∃ u, 0 < f u ∧ Real.log p = t + Z.pos u) ∧
      d ≤ ∑ p ∈ P, Real.log p / p * ∫ v, f (Z.real (-t) * C.frob (p, v)) ∂placesOver D p := by
  obtain ⟨G, good⟩ := ((eventually_cofinite.1 C.eventually_good).image fun p : Nat.Primes => Real.log p).bddAbove
  obtain ⟨B, b⟩ := o.3.exists_bound_of_continuousOn Z.continuous_pos.continuousOn
  replace b u (p : 0 < f u) := abs_le.1 (b u (subset_tsupport _ p.ne'))
  filter_upwards [(C.equidistributed f c o.3).eventually_const_le l, eventually_gt_atTop (G + B)] with t e l
  classical
  refine ⟨(Integers.primesIn (2 * B + 1) (t - B)).filter fun p => ∃ u, 0 < f u ∧ Real.log p = t + Z.pos u, fun p m => ?_,
    e.trans_eq (tsum_eq_sum fun p n => ?_)⟩
  · obtain ⟨u, q, e⟩ := (Finset.mem_filter.1 m).2
    exact ⟨by_contra fun n => by linarith [good ⟨p, n, rfl⟩, b u q], u, q, e⟩
  · refine mul_eq_zero_of_right _ (integral_eq_zero_of_ae (.of_forall fun v => le_antisymm (not_lt.1 fun q => n ?_) (o.1 _)))
    have e : Real.log p = t + Z.pos (Z.real (-t) * C.frob (p, v)) := by simp [Z.pos_mul, Z.pos_real, C.pos_frob]
    exact Finset.mem_filter.2 ⟨Integers.mem_primesIn.2 (by constructor <;> linarith [b _ q]), _, q, e⟩

theorem eventually_reduces (o : IsProfile f) (c : Continuous f) (l : d < mass f) : ∀ᶠ t in atTop, ∀ {s c F} {U : Set Nat.Primes}, 0 < s →
    (∀ (p : Nat.Primes) u, 0 < f u → Real.log p = t + Z.pos u → p ∈ U) →
    (∀ p ∈ C.good, ∀ᵐ v ∂placesOver D p, ∀ u, C.frob (p, v) = u * Z.real t → 0 < f u → 0 < f u * s * (Real.log p / p) * D.ord p v →
      lenTo F v (f u * s * (Real.log p / p) * D.ord p v) ≤ c * (f u * s * (Real.log p / p) * D.ord p v)) → Reduces D U (d * s) c F := by
  filter_upwards [C.eventually_primes o c l] with t ⟨P, m, l⟩ s _ F U hs u k
  refine (Reduces.of_depths P (fun p v => f (Z.real (-t) * C.frob (p, v)) * s * (Real.log p / p))
    (fun p _ v => mul_nonneg (mul_nonneg (o.1 _) hs.le) (by positivity)) (fun p _ => ((C.integrable_frob o c _ p).mul_const _).mul_const _)
    fun p h => (k p (m p h).1).mono fun v k a b => k _ (by simp [← Z.real_comm, Z.real_neg]) ((o.1 _).lt_of_ne' fun e => by simp [e] at a)
      (mul_pos a b)).mono (fun p h => (m p h).2.elim fun _ e => u p _ e.1 e.2) ?_ le_rfl le_rfl
  grw [l, Finset.sum_mul]
  exact Finset.sum_le_sum fun p _ => by simp only [integral_mul_const]; linarith

theorem eventually_vanishes (o : IsOpenProfile φ) (e : C.energy φ ≠ ∞) (m : mass φ < w) (p : 0 < η) : ∀ᶠ ε in 𝓝[>] 0, ∀ α, C.IsPoint ε α →
    ∀ᶠ t in atTop, ∀ a ∈ Icc (0 : ℝ) 1, Vanishes D {p | ∃ z, 0 < φ z ∧ Real.log p = t - Z.pos z} ((a * mass φ - η) * Real.exp (-ε / 2 + t))
      (C.K w (a • φ)) (C.K w (Z.shift (Z.real t) α)) := by
  have hw := (Rules.mass_nonneg o.profile).trans_lt m
  obtain ⟨f, pf, c, l, k⟩ := exists_inner o p
  obtain ⟨κ, k, (q : 0 < κ)⟩ := (k.and self_mem_nhdsWithin).exists
  filter_upwards [Ioc_mem_nhdsGT q, Ioc_mem_nhdsGT (mul_pos (div_pos p hw) q)] with ε h h' α P
  filter_upwards [C.eventually_reduces pf c l] with t r a ha
  have Pt := P.1.shift (Z.real t)
  rw [Z.pos_real] at Pt
  have b := (C.K_smul (w := w) o e ha (by rwa [one_mul])).1
  have b' := Pt.bundle_kernel_jets (Pt.mass_lt (w := w) (mod_cast hw)) ()
  rcases le_or_gt a (η / w) with s | s
  · exact .zero b b' (mul_nonpos_of_nonpos_of_nonneg (by nlinarith [(le_div_iff₀ hw).1 s, ha.1]) (Real.exp_pos _).le)
  have a0 := (div_pos p hw).trans s
  refine ⟨b, b', (r (s := a * Real.exp (-ε / 2 + t)) (by positivity) ?_ fun p good => ?_).mono le_rfl ?_ le_rfl le_rfl⟩
  · exact fun p u x e => ⟨_, (add_pos x q).trans_le (k u 1 x (by simpa using q.le)), by simp [e]⟩
  · filter_upwards [C.crossing_above good] with v cr u e x y
    refine (lenTo_of_reductionLE b b' y ?_).le
    rw [← mul_assoc]
    refine cr (o.smul ha.1) (Pt.isOpen ()) (Pt.isShort ()) (by rw [Rules.mass_smul]; nlinarith [ha.2]) (mul_pos x a0) fun z n => ⟨(Pt.pos_mem (g := ()) n).1, ?_⟩
    rw [e, mul_inv_rev, ← mul_assoc, Pi.smul_apply, smul_eq_mul]
    nlinarith [k u _ x ((P.near n).trans h.2), Pt.thin () z, h'.2]
  · rw [← mul_assoc]; gcongr ?_ * _; nlinarith [ha.2]

end Curve
end GaussianFoundations.Motives
