import Gln.GaussianModel.Foundations.SlidingFunctions.Box.MainMarking
import Gln.GaussianModel.Foundations.SlidingFunctions.Digits.Styles
import Gln.GaussianModel.Foundations.SlidingFunctions.Averages.Basic
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.Linear
import Gln.GaussianModel.Foundations.SlidingFunctions.FunctionSpace.AdmissibleMarks

noncomputable section
namespace GaussianFoundations.SlidingFunctions
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real Matrix
variable {L : Lin} [World L] {ℓ N n : ℕ} [Fact ℓ.Prime] {R : Digits L ℓ} [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow}
  (T : Tower D Z) (c : Lead R) {M : Coefs ℓ} (B : Frame M) {δ δ' : Z → Controls ℓ → ℝ} {η : ℝ} {u : Z}

def Frame.shifted (γ : Z →ₜ* GalQ) (h : RealShift δ) : Style M Z := (B.style γ).addShift (fun _ => δ) fun _ => h

theorem Frame.fits_shifted (γ : Z →ₜ* GalQ) (h : RealShift δ) (p : 0 < n) : (B.shifted γ h).Fits B.top n := B.fits rfl p

@[fun_prop] theorem Frame.confined (γ : Z →ₜ* GalQ) : Confined (B.strength γ) := (B.style γ).narrow.confined

omit [Fact ℓ.Prime] in
theorem isPlain_zero (n) : IsPlain n (0 : Z → Controls ℓ → ℝ) := fun _ _ _ _ _ => by simp; positivity

namespace Tower

variable (M) in
theorem isShift_zero : T.IsShift c M 0 := ⟨⟨∅, fun _ _ _ _ => rfl⟩, fun _ => continuous_const, fun _ => (T.sliding c M).zero_mem⟩

variable {T c} in
theorem IsShift.real (h : T.IsShift c M δ) : RealShift δ := ⟨fun x => (h.continuous x).measurable, h.finitary⟩

theorem marks_shifted (h : RealShift δ) : (B.shifted T.galois h).marks c N n T.galois = T.main c B N n δ := by
  ext1; simp [Style.marks, Frame.shifted, main, natural]; rfl

theorem marks_style : (B.style T.galois).marks c N n T.galois = T.main c B N n 0 := rfl

theorem narrow_style : T.narrow c N n (B.style T.galois) = T.box c B N n 0 := rfl

theorem norm_natural_le (N n δ i ζ) : ‖T.natural c M N n δ i ζ‖ ≤ 1 := c.norm_mark_le ..

theorem neutral_natural (N n δ i ζ) : (T.natural c M N n δ i ζ).In (Neutral ·) := c.neutral_mark _ _ _ _

theorem norm_main_le (N n δ ζ) : ‖T.main c B N n δ ζ‖ ≤ B.strength T.galois ζ := by
  rw [main, Flag.norm_smul _ (B.strength_nonneg ..)]; exact mul_le_of_le_one_right (B.strength_nonneg ..) (T.norm_natural_le ..)

variable {T c B} in
theorem main_eq_zero {ζ} (h : Z.pos ζ ∉ Ioo 0 (1 / 2)) : T.main c B N n δ ζ = 0 := by simp [main, of_not_not (mt (B.pos_mem (γ := T.galois)) h)]

theorem total_strength_le (z) : T.total (B.strength T.galois) z ≤ 8 * B.top :=
  (T.total_le (ξ := 1 / 2) (fun ζ => (abs_of_nonneg (B.strength_nonneg ..)).trans_le (B.strength_le ..)) (by simp)
    (fun ζ h => by grind [B.pos_mem h]) z).trans_eq (by ring)

theorem push_natural {e : Controls ℓ → Fin M.s → ℤ_[ℓ]} (f : Finitary e) (i ζ) :
    R.gate (push 0 n e) • T.natural c M N n δ i ζ = c.mark N n (M.form i (T.galois ζ)) fun x => ↑(δ ζ x) + fracPow n (M.form i (T.galois ζ) ⬝ᵥ e x) :=
  c.push_mark f

theorem galois_natural (u i ζ) :
    R.gate (M.gate 0 n (T.galois u)) • T.natural c M N n (fun ζ => δ (ζ * u⁻¹)) i ζ = T.natural c M N n δ i (ζ * u⁻¹) := by
  rw [natural, natural, c.galois_mark, map_mul, map_inv]

variable (p : 0 < N) (l : N + M.slack ≤ n)
include p l

theorem bddFlags_natural (h : RealShift δ) (i) : BddFlags (T.natural c M N n δ i) := h.finitary.elim fun _ d =>
  ⟨c.measurable_mark (fun _ => M.ample p l ..) ((M.continuous_residue_form n i).comp (map_continuous _)).measurable
    (fun ζ _ _ e => congrArg _ (d ζ e)) fun x => AddCircle.measurable_mk'.comp (h.1 x), 1, T.norm_natural_le c N n δ i⟩

theorem isMarking_main (h : RealShift δ) : IsMarking (B.top ^ 4 * gauss4) (1 / 2) (T.main c B N n δ) :=
  T.marks_shifted c B h ▸ (B.shifted _ h).isMarking c p l (map_continuous _) (B.strength_le _) fun ζ k => by grind [B.pos_mem k]

theorem marked_main (h : RealShift δ) : Marked (T.main c B N n δ) := (T.isMarking_main c B p l h).marked

theorem ae_continuousAt_main (h : T.IsShift c M δ) : ∀ᵐ ζ, ContinuousAt (fun ζ => Sq.mk (T.main c B N n δ ζ)) ζ :=
  T.marks_shifted c B h.real ▸ (B.ae_continuousAt_strength T.galois).mono fun _ k => (B.shifted _ h.real).continuousAt_marks c p l (map_continuous _) k
    (.of_forall fun _ => rfl) fun x => (continuous_const.add ((AddCircle.continuous_mk' _).comp (h.continuous x))).continuousAt

theorem d2_natural_le (h : RealShift δ) (h' : RealShift δ') (i) {ζ} (k : T.galois u ∈ M.level n) (e : ∀ x, |δ (ζ * u) x - δ' ζ x| ≤ η) :
    d2 (T.natural c M N n δ i (ζ * u)) (T.natural c M N n δ' i ζ) ≤ c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ) := by
  rw [natural, map_mul, c.mark_congr (M.residue_form_mul k ..)]
  refine c.d2_mark_le (M.ample p l ..) (h.finitary'.map fun f => (f _ : UnitAddCircle)) (h'.finitary'.map fun f => (f _ : UnitAddCircle)) fun x => ?_
  rw [dist_eq_norm, ← AddCircle.coe_sub]; exact QuotientAddGroup.norm_mk_le_norm.trans (e x)

theorem steady_main (h : RealShift δ) (a : B.a ≤ n) {U : Set Z} {r : ℝ} (r0 : 0 ≤ r) (η0 : 0 ≤ η) (k : ∀ u ∈ U, |Z.pos u| ≤ r)
    (e : ∀ u ∈ U, ∀ ζ, Z.pos ζ ∈ Ioo 0 (1 / 2) → Z.pos (ζ * u) ∈ Ioo 0 (1 / 2) → ∀ x, |δ (ζ * u) x - δ ζ x| ≤ η) :
    T.Steady U (M.level n) (B.top * (4 * r + c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ))) (T.main c B N n δ) := by
  have := c.C_pos; have t := B.top_pos
  have d0 : 0 ≤ B.top * (c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ)) := by positivity
  let f (a b x : ℝ) := (Z.pos ⁻¹' Icc a b).indicator fun _ => x
  have i (a b x) : Integrable (f a b x) := (integrableOn_const (by simp [Z.volume_preimage_pos])).integrable_indicator (Z.measurable_pos measurableSet_Icc)
  have v (a b x) (l : a ≤ b) : ∫ ζ, f a b x ζ = (b - a) * x := by
    simp [f, integral_indicator_const _ (Z.measurable_pos measurableSet_Icc), Measure.real, Z.volume_preimage_pos, l]
  refine ⟨f (-r) r B.top + f (1 / 2 - r) (1 / 2 + r) B.top + f 0 1 (B.top * (c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ))), ((i ..).add (i ..)).add (i ..), ?_, fun ζ u m g => ?_⟩
  · rw [integral_add' ((i ..).add (i ..)) (i ..), integral_add' (i ..) (i ..), v, v, v] <;> linarith
  have s := abs_le.1 (k u m)
  have b (ζ) := (T.norm_main_le c B N n δ ζ).trans (B.strength_le ..)
  have q := Z.pos_mul ζ u
  simp only [f, Pi.add_apply, indicator, mem_preimage, mem_Icc]
  by_cases x : Z.pos ζ ∈ Ioo 0 (1 / 2) <;> by_cases y : Z.pos (ζ * u) ∈ Ioo 0 (1 / 2)
  · rw [main, main, B.strength_mul _ (M.antitone_level a g) (iff_of_true y x), d2_smul _ _ (B.strength_nonneg ..)]
    refine (mul_le_mul (B.strength_le ..) (T.d2_natural_le c p l h h 0 g (e u m ζ x y)) (d2_nonneg ..) t.le).trans ?_
    clear * - x t; grind
  · rw [main_eq_zero y, d2_comm, d2_zero]; refine (b _).trans ?_; clear * - x y t s q d0; grind
  · rw [main_eq_zero x, d2_zero]; refine (b _).trans ?_; clear * - x y t s q d0; grind
  · rw [main_eq_zero x, main_eq_zero y, d2_self]; positivity

omit l in
theorem exists_steady_main (h : T.IsShift c M δ) {ε} (e : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : Z), ∀ᶠ n in atTop, T.Steady U (M.level n) ε (T.main c B N n δ) := by
  obtain ⟨r, r0, hr⟩ := (ContinuousAt.eventually_lt (x₀ := (0 : ℝ)) (f := fun r => B.top * (4 * r + c.C * (ℓ ^ N * r) ^ (3⁻¹ : ℝ))) (g := fun _ => ε)
    (by fun_prop (disch := simp)) continuousAt_const (by simpa)).exists_gt
  have (f) (m : f ∈ range fun x ζ => δ ζ x) : ∀ᶠ u in 𝓝 (1 : Z), ∀ ζ ∈ Z.pos ⁻¹' Icc 0 (1 / 2), |f (ζ * u) - f ζ| < r := by
    have : Continuous f := by obtain ⟨x, rfl⟩ := m; exact h.continuous x
    exact (Z.isCompact_preimage_pos isCompact_Icc).eventually_forall_of_forall_eventually fun ζ _ =>
      ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  refine ⟨_, (h.real.finitary'.finite_range.eventually_all.2 this).and (Z.continuous_pos.abs.continuousAt.eventually_lt (g := fun _ => r) continuousAt_const (by simpa)), ?_⟩
  filter_upwards [eventually_ge_atTop (N + M.slack), eventually_ge_atTop B.a] with n l a
  exact (T.steady_main c B p l h.real a r0.le r0.le (fun u m => m.2.le) fun u m ζ k _ x => (m.1 _ ⟨x, rfl⟩ ζ (Ioo_subset_Icc_self k)).le).imp
    fun _ k => ⟨k.1, k.2.1.trans hr.le, k.2.2⟩

omit p l in
theorem fine_cut : ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ δ, RealShift δ → IsPlain n δ → ∀ j ≥ n ^ 3, ∀ a b,
    T.Fine j (M.level n) ((Z.pos ⁻¹' Ico a b)ᶜ.indicator (T.main c B N n δ)) := by
  obtain ⟨C, -, hC⟩ := M.tame_level
  filter_upwards [M.eventually_slack, eventually_ge_atTop (B.a + C + 1), eventually_cast_ge (2 * (log ℓ + 1)),
    eventually_forall_ge_atTop.2 ((eventually_log_ge (1 / 2)).and <| (eventually_ge_atTop 4).and (Style.eventually_fine T c M B.top))]
    with n l large big F N p ten δ h k j o a b
  obtain ⟨j1, j2, F⟩ := F j ((Nat.le_self_pow (by simp) n).trans o)
  have near {ζ} (m : B.strength T.galois ζ ≠ 0) : |Z.pos ζ| ≤ 1 / 2 := (abs_of_pos (B.pos_mem m).1).trans_le (B.pos_mem m).2.le
  have n1 : 1 / 2 ≤ √n := by linarith [one_le_sqrt.2 (show (1 : ℝ) ≤ n by norm_cast; omega)]
  rw [← T.marks_shifted c B h, ← Style.marks_restrict _ _ _ _ _ (Z.measurable_pos measurableSet_Ico).compl]
  refine F (J := {0, 1 / 2, a, b}) (ρ := exp (n ^ 2)) p (l N ten) (hC n (by omega) _ ?_) le_rfl ((B.fits_shifted _ h p).restrict ..)
    (fun ζ m => (near (right_ne_zero_of_mul m)).trans j1) (fun ζ u g J => ?_) (Finset.card_le_four.trans j2) (exp_pos _).le ?_
  · exact_mod_cast (Nat.mul_le_mul_right n ((show C ≤ n by omega).trans (Nat.le_self_pow (by simp) n))).trans o
  · have q := Z.pos_mul ζ u
    have side (x) (m : x ∈ ({0, 1 / 2, a, b} : Finset ℝ)) : (x ≤ Z.pos (ζ * u) ↔ x ≤ Z.pos ζ) ∧ (Z.pos (ζ * u) ≤ x ↔ Z.pos ζ ≤ x) := by have := J x m; clear * - this q; grind
    have e := B.strength_mul T.galois (ζ := ζ) (M.antitone_level (by omega) g) (by simp only [mem_Ioo, ← not_le, side 0 (by simp), side (1 / 2) (by simp)])
    refine ⟨?_, fun m => ⟨rfl, fun x => ?_⟩⟩
    · simp only [Style.restrict_strength, indicator, mem_compl_iff, mem_preimage, mem_Ico, ← not_le, side a (by simp), side b (by simp)]; congr 1
    · replace m : B.strength T.galois ζ ≠ 0 := right_ne_zero_of_mul m
      refine (dist_add_left _ _ _).trans_le ?_
      rw [dist_eq_norm, ← AddCircle.coe_sub]; exact QuotientAddGroup.norm_mk_le_norm.trans (by simpa [q] using k _ _ x ((near (e.trans_ne m)).trans n1) ((near m).trans n1))
  · have o : (n : ℝ) ^ 3 ≤ j := mod_cast o
    rw [← exp_log (x := ℓ) (mod_cast (Fact.out : ℓ.Prime).pos), ← exp_nat_mul, ← exp_add, exp_le_exp]
    have : (N : ℝ) * log ℓ ≤ n ^ 2 * log ℓ := by gcongr; norm_cast; nlinarith
    linarith [mul_le_mul_of_nonneg_left big (sq_nonneg (n : ℝ))]

omit p l in
theorem fine_main : ∀ᶠ n in atTop, ∀ N > 0, 10 * N ≤ n → ∀ δ, RealShift δ → IsPlain n δ → ∀ j ≥ n ^ 3, T.Fine j (M.level n) (T.main c B N n δ) :=
  (T.fine_cut c B).mono fun n f N p l δ h k j o => by simpa using f N p l δ h k j o 0 0

variable [Averaging L]

theorem total_main_le (h : RealShift δ) (z) : T.total (‖T.main c B N n δ ·‖) z ≤ 8 * B.top :=
  (T.total_mono (T.marked_main c B p l h).norm (B.confined _) (T.norm_main_le c B N n δ) z).trans (T.total_strength_le B z)

theorem norm_box_le (h : RealShift δ) (t z) : ‖T.box c B N n δ t z‖ ≤ 8 * B.top :=
  (T.norm_avg_le (T.marked_main c B p l h) t z).trans (T.total_main_le c B p l h z)

theorem momentLE_box (h : RealShift δ) (t z) : (T.box c B N n δ t z).MomentLE ((8 * B.top) ^ 4 * gauss4) := by
  convert T.momentLE_avg (T.isMarking_main c B p l h) t z using 1; ring

theorem height_box_le (h : RealShift δ) (t z) : (T.box c B N n δ t z).height ≤ .ofReal (exp (Z.pos z - t) * (8 * B.top) ^ 2 / 4) :=
  (T.height_avg_le (T.marked_main c B p l h) t z).trans <| by
    have := T.total_nonneg (fun ζ => Flag.norm_nonneg (T.main c B N n δ ζ)) z
    grw [T.total_main_le c B p l h]

theorem box_mul (h : RealShift δ) (o : Z.pos u = 0) (k : T.galois u ∈ M.level B.a) (t z) :
    T.box c B N n δ t (u * z) = R.gate (M.gate 0 n (T.galois u)) • T.box c B N n (fun ζ => δ (ζ * u⁻¹)) t z := by
  have := T.avg_translate (T.main c B N n δ) u⁻¹ t z
  simp only [Z.pos_inv, o, neg_zero, sub_zero, inv_inv] at this
  rw [← T.avg_aut (T.marked_main c B p l (h.comp (measurable_mul_const _))), box, ← this]
  congr 1; ext1 ζ
  rw [main, main, aut_smul, galois_natural, B.strength_mul _ (by rwa [map_inv, inv_mem_iff]) (by simp [Z.pos_mul, o])]

theorem box_zero_mul (o : Z.pos u = 0) (k : T.galois u ∈ M.level B.a) (t z) :
    T.box c B N n 0 t (u * z) = R.gate (M.gate 0 n (T.galois u)) • T.box c B N n 0 t z := T.box_mul c B p l .zero o k t z

theorem d2_aut_box_le (h : RealShift δ) (h' : RealShift δ') (τ : Aut L) (t z) : d2 (τ • T.box c B N n δ t z) (T.box c B N n δ' t z) ≤
    T.total (fun ζ => B.strength T.galois ζ * d2 (τ • T.natural c M N n δ 0 ζ) (T.natural c M N n δ' 0 ζ)) z := by
  have m := T.marked_main c B p l h
  simpa only [← T.avg_aut m, main, aut_smul, d2_smul _ _ (B.strength_nonneg ..)] using T.d2_avg_le (m.aut τ) (T.marked_main c B p l h') t z

theorem push_box (h : RealShift δ) {e : Controls ℓ → Fin M.s → ℤ_[ℓ]} (f : Finitary e) (t z) : R.gate (push 0 n e) • T.box c B N n δ t z =
    T.avg (fun ζ => B.strength T.galois ζ • c.mark N n (M.form 0 (T.galois ζ)) fun x => ↑(δ ζ x) + fracPow n (M.form 0 (T.galois ζ) ⬝ᵥ e x)) t z := by
  simp only [← T.avg_aut (T.marked_main c B p l h), main, aut_smul, T.push_natural c f]

theorem d2_push_box_le (h : RealShift δ) (h' : RealShift δ') {e : Controls ℓ → Fin M.s → ℤ_[ℓ]} (f : Finitary e) (t z) (η0 : 0 ≤ η)
    (k : ∀ᵐ ω ∂weights D, let ζ := T.θ ω * z⁻¹
      Z.pos ζ ∈ Ioo 0 (1 / 2) → ∀ x, dist (↑(δ ζ x) + fracPow n (M.form 0 (T.galois ζ) ⬝ᵥ e x)) ↑(δ' ζ x) ≤ η) :
    d2 (R.gate (push 0 n e) • T.box c B N n δ t z) (T.box c B N n δ' t z) ≤ 8 * B.top * (c.C * (ℓ ^ N * η) ^ (3⁻¹ : ℝ)) := by
  have := c.C_pos
  grw [T.d2_aut_box_le c B p l h h', ← T.total_strength_le B z, ← T.total_mul_const]
  refine integral_mono_of_nonneg (.of_forall fun _ => mul_nonneg (B.strength_nonneg ..) (d2_nonneg ..))
    ((T.integrable_total (B.confined _) z).mul_const _) (k.mono fun ω k => ?_)
  by_cases s : B.strength T.galois (T.θ ω * z⁻¹) = 0
  · simp only [s, zero_mul, le_rfl]
  refine mul_le_mul_of_nonneg_left ?_ (B.strength_nonneg ..)
  rw [T.push_natural c f]
  exact c.d2_mark_le (M.ample p l ..) ((h.finitary'.pair f).map fun a => (a.1 _ : UnitAddCircle) + fracPow n (_ ⬝ᵥ a.2))
    (h'.finitary'.map fun f => (f _ : UnitAddCircle)) (k (B.pos_mem s))

omit p l in
theorem lipschitz_box : ∃ C > 0, ∀ N > 0, ∀ n, N + M.slack ≤ n → ∀ t z, ∀ r ≥ 0,
    d2 (T.box c B N n 0 t z) (T.box c B N n 0 t (z * Z.real r)) ≤ C * (r + exp (-Z.pos z / 4)) := by
  obtain ⟨C, C0, h⟩ := T.lipschitz_avg
  have t0 := B.top_pos
  refine ⟨B.top * (20 + 4 * C), by positivity, fun N p n l t z r r0 => (h _ B.top 0 {0, 1 / 2} (T.marked_main c B p l .zero)
    (fun ζ => (T.norm_main_le ..).trans (B.strength_le ..)) (by simp) (fun ζ r r0 k => ?_) t z r r0).trans ?_⟩
  · rw [main, natural, B.strength_mul _ (by rw [Box.map_real]; exact one_mem _) (by clear h; simp [Z.pos_mul] at k ⊢; grind), map_mul, Box.map_real, mul_one]; rfl
  · grw [T.total_main_le c B p l .zero]; norm_num
    nlinarith [mul_nonneg t0.le (mul_nonneg C0.le r0), mul_pos t0 (exp_pos (-Z.pos z / 4))]

end GaussianFoundations.SlidingFunctions.Tower
