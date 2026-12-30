import Gln.GaussianModel.RankTwo.Arithmetic.Sampling.TraceMeanSquare

noncomputable section
namespace RankTwoForms.Arithmetic
open GaussianFoundations GaussianFoundations.Integers GaussianFoundations.Zeros Filter Topology MeasureTheory Set UnitAddTorus

variable {b : RayPrime → ℝ} {c : RayPrime → ℂ} {η : ℝ}

namespace Sampling

theorem sum_windows {A : Type*} [AddCommMonoid A] (h : 0 ≤ η) (f : RayPrime → A) (t : ℝ) (M : ℕ) :
    ∑ j ∈ .range M, ∑ p ∈ primesIn η (t + (j : ℕ) * η), f p = ∑ p ∈ primesIn (M * η) t, f p := by
  classical
  induction M with
  | zero => exact (Finset.sum_eq_zero fun p m => by simp at m).symm
  | succ M ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_union (Finset.disjoint_left.2 fun p a b => (mem_primesIn.1 a).2.not_ge (mem_primesIn.1 b).1)]
    have : 0 ≤ M * η := by positivity
    congr 1; ext p
    simp only [Finset.mem_union, mem_primesIn, mem_Ico, Nat.cast_succ]
    grind

theorem primesIn_le_one (l : η ≤ 1) (P) : primesIn η P ⊆ primesIn 1 P := fun _ m => mem_primesIn.2 (Ico_subset_Ico_right (by simpa) (mem_primesIn.1 m))

theorem tendsto_of_near {f : ℝ → ℂ} (C : ℝ) (h : ∀ δ > 0, ∃ g : ℝ → ℂ, Tendsto g atTop (𝓝 0) ∧ ∀ᶠ P in atTop, ‖f P - g P‖ ≤ C * δ) : Tendsto f atTop (𝓝 0) :=
  NormedAddGroup.tendsto_nhds_zero.2 fun ε e => by
    obtain ⟨δ, p, l⟩ := exists_pos_mul_lt e (C + 1)
    obtain ⟨g, t, h⟩ := h δ p
    filter_upwards [NormedAddGroup.tendsto_nhds_zero.1 t δ p, h] with P _ _
    linarith [norm_le_insert' (f P) (g P)]

theorem _root_.RankTwoForms.Arithmetic.Cancels.mul_norm (h : Cancels c) {C} (bdd : ∀ᶠ P in atTop, ∑ p ∈ primesIn 1 P, ‖c p‖ ≤ C) {ψ : AddChar LogLeg Circle} (cont : Continuous ψ) :
    Cancels fun p => c p * ψ (Real.log p, 0) := fun η ⟨pos, le⟩ => tendsto_of_near C fun δ d => by
  obtain ⟨r, q, near⟩ := Metric.continuous_iff.1 (show Continuous fun t : ℝ => (ψ (t, 0) : ℂ) by fun_prop) 0 δ d
  obtain ⟨M, l, one⟩ := (((tendsto_const_div_atTop_nhds_zero_nat η).eventually_le_const q).and (eventually_ge_atTop 1)).exists
  have eq : M * (η / M) = η := by field_simp
  have q : 0 < η / M := by positivity
  refine ⟨fun P => ∑ j ∈ .range M, (∑ p ∈ primesIn (η / M) (P + (j : ℕ) * (η / M)), c p) * ψ (P + (j : ℕ) * (η / M), 0), ?_, bdd.mono fun P bdd => ?_⟩
  · refine (tendsto_finsetSum (a := 0) _ fun j _ => squeeze_zero_norm (fun _ => by simp) (tendsto_norm_zero.comp
      ((h _ ⟨q, (div_le_self pos.le (mod_cast one)).trans le⟩).comp (tendsto_atTop_add_const_right _ ((j : ℕ) * (η / M)) tendsto_id)))).trans (by simp)
  grw [← bdd, ← Finset.sum_le_sum_of_subset_of_nonneg (primesIn_le_one le P) fun _ _ _ => norm_nonneg _]
  generalize η / M = a at *
  rw [← eq, ← sum_windows q.le, ← sum_windows q.le]
  simp only [Finset.sum_mul, ← Finset.sum_sub_distrib, ← mul_sub]
  refine norm_sum_le_of_le _ fun j _ => norm_sum_le_of_le _ fun p m => norm_mul_le_of_le le_rfl ?_
  generalize P + j * a = t at m
  obtain ⟨x, y⟩ := mem_primesIn.1 m
  rw [show (Real.log p, 0) = ((Real.log p - t, 0) + (t, 0) : LogLeg) by simp, ψ.map_add_eq_mul, Circle.coe_mul, ← sub_one_mul]
  simpa [dist_eq_norm, ← Prod.zero_eq_mk] using (near (Real.log p - t) (abs_lt.2 (by constructor <;> linarith))).le

theorem lift_frob (p : RayPrime) : (Posn.lift (0, p.frob.2.1, 0)).2.1 = p.leg.log.2.1 := funext fun i =>
  congrArg Subtype.val (AddCircle.equivIco_coe_eq (Ico_subset_Ico_right (by norm_num) (datum.turn_mem p.out i)))

theorem exists_poly {G : (Fin datum.d → ℝ) → ℂ} (cont : Continuous G) (one : ∀ x, ‖G x‖ ≤ 1) (η u) {δ ε} (d : 0 < δ) (e : 0 < ε) :
    ∃ K : Set (UnitAddTorus (Fin datum.d)), IsCompact K ∧ volume K < ε ∧ ∃ q ∈ Submodule.span ℂ (range mFourier),
      ∀ p : RayPrime, ‖(cubeAt η u).indicator G p.leg.log.2.1 - q p.frob.2.1‖ ≤ K.indicator 1 p.frob.2.1 + δ := by
  let D : Set (UnitAddTorus (Fin datum.d)) := ⋃ i, (· i) ⁻¹' ((↑) '' ({-2⁻¹, u i, u i + η} : Set ℝ))
  have closed : IsClosed D := isClosed_iUnion_of_finite fun i => (toFinite _).isClosed.preimage (continuous_apply i)
  have : NullSingletonClass (volume : Measure UnitAddCircle) := ⟨fun x => by simpa using AddCircle.volume_closedBall 1 (x := x) 0⟩
  have null : volume D = 0 := measure_iUnion_null fun i => Measure.pi_eval_preimage_null _ ((toFinite _).measure_zero _)
  obtain ⟨r, pos, small⟩ := ((tendsto_measure_cthickening_of_isCompact closed.isCompact).eventually_lt_const (null.trans_lt e)).exists_gt
  obtain ⟨φ, zero, out, mem⟩ := exists_continuous_zero_one_of_isClosed closed Metric.isOpen_thickening.isClosed_compl
    (disjoint_compl_right_iff_subset.2 (Metric.self_subset_thickening pos D))
  let g (x) := (cubeAt η u).indicator G (Posn.lift (0, x, 0)).2.1
  have bdd x : ‖g x‖ ≤ 1 := (norm_indicator_le_norm_self ..).trans (one _)
  have c : Continuous fun x => φ x • g x := continuous_iff_continuousAt.2 fun x => by
    by_cases m : x ∈ D
    · simpa [ContinuousAt, zero m] using (φ.continuous.tendsto' x 0 (zero m)).zero_smul_isBoundedUnder_le (isBoundedUnder_of ⟨1, bdd⟩)
    simp only [D, mem_iUnion, image_insert_eq, image_singleton, mem_preimage, mem_insert_iff, mem_singleton_iff, not_exists, not_or] at m
    have lift i : ContinuousAt (fun x => (Posn.lift (0, x, 0)).2.1 i) x :=
      continuousAt_subtype_val.comp ((AddCircle.continuousAt_equivIco 1 _ (m i).1).comp (f := fun x : UnitAddTorus _ => x i) (continuousAt_apply i x))
    have le i (a : ℝ) (n : x i ≠ a) : ∀ᶠ y in 𝓝 x, a ≤ (Posn.lift (0, y, 0)).2.1 i ↔ a ≤ (Posn.lift (0, x, 0)).2.1 i := by
      obtain l | l := Ne.lt_or_gt fun e : (Posn.lift (0, x, 0)).2.1 i = a => n (e ▸ congr($(position_lift (0, x, 0)).2.1 i).symm)
      exacts [((lift i).eventually_lt_const l).mono fun _ k => iff_of_false k.not_ge l.not_ge, ((lift i).eventually_const_le l).mono fun _ k => iff_of_true k l.le]
    have same : ∀ᶠ y in 𝓝 x, (Posn.lift (0, y, 0)).2.1 ∈ cubeAt η u ↔ (Posn.lift (0, x, 0)).2.1 ∈ cubeAt η u :=
      (eventually_all.2 fun i => (le i _ (m i).2.1).and (le i _ (m i).2.2)).mono fun y h => forall_congr' fun i => (h i).1.and (lt_iff_lt_of_le_iff_le (h i).2)
    refine φ.continuous.continuousAt.smul ?_
    by_cases i : (Posn.lift (0, x, 0)).2.1 ∈ cubeAt η u
    exacts [(cont.continuousAt.comp (continuousAt_pi.2 lift)).congr (same.mono fun _ h => (indicator_of_mem (h.2 i) G).symm),
      continuousAt_const.congr (same.mono fun _ h => (indicator_of_notMem (mt h.1 i) G).symm)]
  obtain ⟨q, m, l⟩ := (Submodule.dense_iff_topologicalClosure_eq_top.2 span_mFourier_closure_eq_top).exists_dist_lt ⟨_, c⟩ d
  refine ⟨_, closed.isCompact.cthickening, small, q, m, fun p => ?_⟩
  rw [← lift_frob]
  generalize p.frob.2.1 = x
  refine (norm_sub_le_norm_sub_add_norm_sub (g x) (φ x • g x) _).trans (add_le_add ?_ (dist_eq_norm _ (q x) ▸ (ContinuousMap.dist_apply_le_dist x).trans l.le))
  by_cases i : x ∈ Metric.cthickening r D
  · grw [show g x - φ x • g x = (1 - φ x) • g x by module, norm_smul_of_nonneg (sub_nonneg.2 (mem x).2), ← (mem x).1]; simpa [i] using bdd x
  · simp [i, out fun k => i (Metric.thickening_subset_cthickening _ _ k)]

end Sampling
open Sampling

variable {L : Lin} [World L] [Sheaves L] [Places L] {Θ : Integers.Theta L} {Z : Flow} {N : Cover Θ Z} {Fr : RayPrime → Z} {σ : URep Z}

namespace AreClasses
variable (F : AreClasses N Fr) (irr : σ.Irreducible)
include F irr

theorem sum_turns {K : Set (UnitAddTorus (Fin datum.d))} (k : IsCompact K) {c} (lt : volume K < .ofReal c) :
    ∀ᶠ P in atTop, ∑ p ∈ primesIn 1 P, Real.log p / p * ‖σ.char (Fr p)‖ ^ 2 * K.indicator 1 p.frob.2.1 ≤ c := by
  classical
  refine (F.sum_compact irr (K := Icc 0 1 ×ˢ K) (c := c) (isCompact_Icc.prod k) (by simpa [Measure.volume_eq_prod])).mono fun P h => ?_
  refine (h {p ∈ primesIn 1 P | p.frob.2.1 ∈ K} fun p m => ?_).trans_eq' (by simp [Finset.sum_filter, indicator_apply])
  simp at m ⊢; grind

theorem cancels {a : RayPrime → ℂ} (sq : BoundedSquares (‖a ·‖)) (no : ¬CorrelatesWithTrace Θ a) (two : σ.dim ≤ 2) {ψ : AddChar LogLeg Circle} (cont : Continuous ψ)
    (h : η ∈ Ioc 0 1) (u) (j : RayClass) :
    Tendsto (fun P => ∑ p ∈ primesAt η (P, u, j.lift), (Real.log p / p : ℝ) * a p * σ.char (Fr p) * ψ p.leg.log) atTop (𝓝 0) := by
  obtain ⟨C, sq⟩ := sq
  let c (p : RayPrime) : ℂ := (Real.log p / p : ℝ) * a p * σ.char (Fr p) * if p.frob.2.2 = j then 1 else 0
  have norm p : ‖c p‖ ≤ Real.log p / p * ‖a p‖ * ‖σ.char (Fr p)‖ := by
    simp only [c, norm_mul, Complex.norm_of_nonneg (weight_pos p).le]; exact mul_le_of_le_one_right (by positivity) (by split <;> simp)
  have le p {δ : ℝ} (d : 0 < δ) : δ * ‖c p‖ ≤ δ ^ 2 * (Real.log p / p * ‖a p‖ ^ 2) / 2 + Real.log p / p * ‖σ.char (Fr p)‖ ^ 2 / 2 := by
    grw [norm]; linarith [mul_nonneg (weight_pos p).le (sq_nonneg (δ * ‖a p‖ - ‖σ.char (Fr p)‖))]
  have bound {K : Set (UnitAddTorus _)} (k : IsCompact K) {δ : ℝ} (d : 0 < δ) (lt : volume K < .ofReal (δ ^ 2)) :
      ∀ᶠ P in atTop, ∑ p ∈ primesIn 1 P, ‖c p‖ * K.indicator 1 p.frob.2.1 ≤ (C + 1) / 2 * δ := by
    filter_upwards [sq, F.sum_turns irr k lt] with P sq few
    refine le_of_mul_le_mul_left (le_trans ?_ (show δ ^ 2 * C / 2 + δ ^ 2 / 2 ≤ _ by linarith)) d
    nth_grw 2 [← few]; grw [← sq]
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases m : p.frob.2.1 ∈ K
    · simpa only [indicator_of_mem m, Pi.one_apply, mul_one] using le p d
    · simp only [indicator_of_notMem m, mul_zero]; positivity
  have poly q (m : q ∈ Submodule.span ℂ (range mFourier)) : Cancels fun p => c p * q p.frob.2.1 := fun η h => by
    induction m using Submodule.span_induction with
    | mem _ m =>
      obtain ⟨k, rfl⟩ := m
      choose ρ i d e using F.exists_twist irr k
      have sum (x : RayClass) : ∑ χ : AddChar RayClass ℂ, χ (-j) * χ x = Fintype.card RayClass * if x = j then 1 else 0 := by
        simp [← AddChar.map_add_eq_mul, AddChar.sum_apply_eq_ite, neg_add_eq_sub, sub_eq_zero]
      have coe (χ : AddChar RayClass ℂ) x : (AddChar.circleEquivComplex.symm χ x : ℂ) = χ x := rfl
      have t := (tendsto_finsetSum .univ fun (χ : AddChar RayClass ℂ) _ => (not_not.1 (fun n =>
        no ⟨Z, N, Fr, ρ (AddChar.circleEquivComplex.symm χ), F, i _, d _ ▸ two, n⟩) η h).const_mul (χ (-j))).div_const (Fintype.card RayClass : ℂ)
      simp only [mul_zero, Finset.sum_const_zero, zero_div, Finset.mul_sum, e, coe] at t
      refine t.congr fun P => ?_
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun p _ => div_eq_of_eq_mul (by simp) (.trans ?_ (congr($(sum p.frob.2.2) *
        ((Real.log p / p : ℝ) * a p * σ.char (Fr p) * mFourier k p.frob.2.1)).trans (by simp only [c]; ring)))
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    | zero => simp
    | add _ _ _ _ x y => simpa [mul_add, Finset.sum_add_distrib] using x.add y
    | smul z _ _ x => simpa [Finset.mul_sum, mul_left_comm] using x.const_mul z
  let G := (cubeAt η u).indicator fun x => (ψ (0, x, j.lift) : ℂ)
  have key : Cancels fun p => c p * G p.leg.log.2.1 := fun ℓ h => tendsto_of_near (3 * (C + 1) / 2) fun δ d => by
    obtain ⟨K, k, lt, q, m, near⟩ := exists_poly (G := fun x => ψ (0, x, j.lift)) (by fun_prop) (by simp) η u d (ε := .ofReal (δ ^ 2)) (by positivity)
    refine ⟨_, poly q m ℓ h, ?_⟩
    filter_upwards [bound k d lt, bound isCompact_univ two_pos (by norm_num)] with P x y
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    grw [norm_sum_le, Finset.sum_le_sum_of_subset_of_nonneg (primesIn_le_one h.2 P) fun _ _ _ => norm_nonneg _,
      Finset.sum_le_sum fun p _ => norm_mul_le_of_le (le_refl ‖c p‖) (near p)]
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, indicator_univ, Pi.one_apply] at y ⊢
    nlinarith
  refine (key.mul_norm ((bound isCompact_univ two_pos (by norm_num)).mono fun P => le_trans (Finset.sum_le_sum fun p _ =>
    norm_mul_le_of_le le_rfl ((norm_indicator_le_norm_self ..).trans (by simp)))) cont η h).congr fun P => ?_
  rw [primesAt, Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [c, G, ← cls_eq_iff, indicator]
  split_ifs <;> try simp_all only [mul_zero, zero_mul, and_self, not_true, false_and, and_false]
  rw [mul_one, mul_assoc, ← Circle.coe_mul, ← ψ.map_add_eq_mul, ← ‹_ ∧ p.cls = j.lift›.2]; congr 3; ext <;> simp

end AreClasses
end RankTwoForms.Arithmetic
