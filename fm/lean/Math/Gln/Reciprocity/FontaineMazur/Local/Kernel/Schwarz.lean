import Gln.Reciprocity.FontaineMazur.Local.Kernel.Germs
import Gln.Reciprocity.FontaineMazur.Local.Kernel.PairComparison
import Gln.Reciprocity.FontaineMazur.Local.Kernel.Scalar

noncomputable section

open MeasureTheory Set Real Filter Topology MetricLattice

namespace FontaineMazurTheory.Local.Kernel

open Cover

variable {K : Type} [Group K] [SheetGroup K] {Λ : DepthSpace} {P : PrimeDepths Λ} {law : FrobeniusLaw K}
  {G : Ground Λ} {V : Places P law} {Q Q' : Form K} {κ : (Pt K → ℝ) → Λ} {E f D χ : Pt K → ℝ} {q : Λ}

open Germs

theorem Exceeds.exists_fits (lt : Exceeds E f D) (hE : IsBump E) (hf : Off f) (hD : IsBump D) :
    ∃ F g D', IsTestDivisor F ∧ IsTestDivisor g ∧ IsTestDivisor D' ∧ Off g ∧ F ≤ E ∧ f ≤ g ∧ D ≤ D' ∧
      Fits F (reflect g) D' := by
  have := hE.continuous; have := hf.continuous; have := hD.continuous
  have o : IsOpen {z : ℝ × Pt K × Pt K | D z.2.2 + z.1 + (f z.2.1 + z.1) / z.2.2.freq + z.1 < E (z.2.1 * z.2.2)} :=
    isOpen_lt (by fun_prop (disch := intros; positivity)) (by fun_prop)
  obtain ⟨r, r0, sub⟩ := ((isCompact_singleton (x := (0 : ℝ))).prod
    (hf.hasCompactSupport.isCompact.prod hD.hasCompactSupport.isCompact)).exists_thickening_subset_open o
    (by rintro ⟨_, φ, x⟩ ⟨rfl, a, b⟩; simpa using lt φ a x b)
  obtain ⟨s, s0, zero⟩ := Metric.eventually_nhds_iff.1 (vanishes hf)
  obtain ⟨t, t0, small⟩ := exists_between (lt_min r0 (half_pos s0))
  rw [lt_min_iff] at small
  obtain ⟨F, hF, FE, EF, -⟩ := hE.exists_test_below t0
  obtain ⟨g, hg, fg, gf, -, ng, -⟩ := hf.exists_test_above t0
  obtain ⟨D', hD', le, ge, -, nD, -⟩ := hD.exists_test_above t0
  refine ⟨F, g, D', hF, hg, hD', off_of_eventually hg.isBump ?_, FE, fg, le, fun x y hx hy => ?_⟩
  · refine Metric.eventually_nhds_iff.2 ⟨t, t0, fun x near => by_contra fun ne => ?_⟩
    obtain ⟨y, ne, close⟩ := ng x ne
    exact ne (zero (by linarith [dist_triangle_left y 1 x, small.2]))
  obtain ⟨φ, a, a'⟩ := ng x⁻¹ (right_ne_zero_of_mul hx.ne')
  obtain ⟨z, b, b'⟩ := nD y hy.ne'
  have key : D y + t + (f x⁻¹ + t) / y.freq + t < E (x⁻¹ * y) := @sub (t, x⁻¹, y) <|
    Metric.mem_thickening_iff.2 ⟨(0, φ, z), ⟨rfl, subset_tsupport _ a, subset_tsupport _ b⟩,
      max_lt (by simpa [abs_of_pos t0] using small.1) (max_lt (a'.trans small.1) (b'.trans small.1))⟩
  have : (f x⁻¹ + t) / y.freq ≤ F (x⁻¹ * y) - D' y := by linarith [EF (x⁻¹ * y), ge y]
  rw [div_le_iff₀ y.frequency_pos₂] at this
  rw [reflect_apply, mul_inv_cancel_left₀ x.frequency_pos₂.ne']
  linarith [gf x⁻¹]

theorem Off.exists_exceeds (hf : Off f) :
    ∃ χ, Off χ ∧ ∀ t > (0 : ℝ), Off (f + t • χ) ∧ ∃ D, IsBump D ∧ 0 < D 1 ∧ Exceeds (f + t • χ) f D := by
  obtain ⟨χ, -, o, one⟩ := exists_cover hf
  refine ⟨χ, o, fun t t0 => ⟨off_add hf (off_smul o t0.le), ?_⟩⟩
  have := hf.continuous; have := o.continuous
  have ev : ∀ᶠ x : Pt K in 𝓝 1, ∀ φ ∈ tsupport f, t / 2 + f φ / x.freq < f (φ * x) + t * χ (φ * x) :=
    hf.hasCompactSupport.isCompact.eventually_forall_of_forall_eventually fun φ mem =>
      ContinuousAt.eventually_lt (by fun_prop (disch := positivity)) (by fun_prop) (by simp [one φ mem]; linarith)
  obtain ⟨U, hU, oU, mem⟩ := eventually_nhds_iff.1 ev
  obtain ⟨D, hD, le, e, sub⟩ := exists_plateau isCompact_singleton oU (singleton_subset_iff.2 mem)
  refine ⟨(t / 2) • D, hD.isBump.smul (half_pos t0).le, by simpa [e] using t0, fun φ a x b => ?_⟩
  exact (add_le_add (mul_le_of_le_one_right (half_pos t0).le (le x)) le_rfl).trans_lt
    (hU x (sub (tsupport_smul_subset_right (fun _ => t / 2) D b)) φ a)

namespace IsKernel

variable (h : IsKernel G V Q κ)
include h

theorem schwarz (hE : IsBump E) (hf : Off f) (hD : IsBump D) (lt : Exceeds E f D) (Q' : Form K) :
    ∀ᶠ d in atTop, ∀ {S : (Pt K → ℝ) → G.Sub}, IsCurve V Q' d S → (S E).red (κ f) ≤ (S D).red (κ f) := by
  have := h.split; have := neBot h.hasCurve
  by_cases has : ¬G.HasCurve V Q'
  · refine .of_forall fun d S hS => (has ?_).elim
    have := hS.rightTranslate (.central (-log d))
    rw [Pt.frequency_central, exp_neg, exp_log hS.pos, inv_mul_cancel₀ hS.pos.ne'] at this
    exact ⟨_, this⟩
  obtain ⟨F, g, D', hF, hg, hD', o, FE, fg, le, fits⟩ := lt.exists_fits hE hf hD
  have o' := off_reflect o
  obtain ⟨C, tg, tF, hC⟩ := ((eventually_tame h.hasCurve hg.reflect).and
    ((eventually_tame (not_not.1 has) hF).and (eventually_ge_atTop 1))).exists
  obtain ⟨d₀, small⟩ := exists_excess_le G V Q Q' C
  filter_upwards [eventually_ge_atTop d₀, admissible hF.isBump, admissible hD'.isBump] with d' hd' aF aD S' hS'
  refine Bundle.Sub.red_le_of_depth_le (lengthMod_nonpos_iff.1 ?_) (kernel_mono h hf o fg)
  refine (lengthMod_mono le_rfl (hS'.anti hF.isDivisor hE.isDivisor FE) (hS'.anti hD.isDivisor hD'.isDivisor le)).trans
    (le_of_forall_pos_le_add fun ε pos => ?_)
  obtain ⟨d, hd, two, ag, e, near⟩ := ((eventually_ge_atTop d₀).and ((eventually_gt_atTop 2).and
    ((admissible o'.1).and ((relVal_eq G V Q o').and (lengthMod_near h o' (half_pos pos)))))).exists
  have d0 : 0 < d := by linarith
  obtain ⟨S, hS⟩ := h.hasCurve.exists_curve d0
  obtain ⟨θ, θ0, small⟩ := small hd hd' hS hS' tg tF o'.one_notMem (ε / 2 / d) (by positivity)
  obtain ⟨ξ, t, ξ0, n, e, near⟩ := (tame.and (positive.and ((narrow θ0).and ((e hS).and (near hS))))).exists
  have small := small (.zero tg.zero_le) (t.mono hC) n hD'.isBump (hS'.finDeg hD' aD) fits
  rw [zero_add, zero_add, left_one, ← e, ← mul_assoc, div_mul_cancel₀ _ d0.ne'] at small
  have N : Near (S (reflect g)) (S ξ) (κ g) (ε / 2) := fun δ hδ => by
    have := abs_le.1 (near δ hδ)
    rw [h.map_reflect o, ← e, lengthMod_eq] at this
    exact abs_le.2 ⟨le_of_mul_le_mul_left (by linarith [this.2]) d0, le_of_mul_le_mul_left (by linarith [this.1]) d0⟩
  have key := N.lengthMod_le_excess (hS.finDeg hg.reflect ag) (hS.finDeg t.1 (t.admissible (by linarith)))
    (hS'.finDeg hF aF) (hS'.finDeg hD' aD) (h.nonneg o)
  exact le_of_mul_le_mul_left (by linarith) (pos_of_mul_pos_right (ξ0.trans_eq e.symm) d0.le)

theorem le_of_germ (hE : Off E) (hD : IsBump D) (pos : 0 < D 1) (h0 : 0 ≤ q)
    (H : ∃ᶠ d in atTop, ∃ S : (Pt K → ℝ) → G.Sub, IsCurve V Q d S ∧ (S E).red q ≤ (S D).red q) : q ≤ κ E :=
  le_of_below h hE hD.isDivisor
    (below hD.nonneg (half_pos pos) ((hD.continuous.tendsto 1).eventually_const_le (half_lt_self pos))) h0 H

theorem le_of_forall_add (hf : Off f) (hχ : Off χ) (H : ∀ t > (0 : ℝ), q ≤ κ (f + t • χ)) : q ≤ κ f := by
  have lim : Tendsto (fun t : ℝ => κ f + t • κ χ) (𝓝[>] 0) (𝓝 (κ f)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun t (t0 : 0 < t) => ?_)
  rw [← h.map_smul hχ t0.le, ← h.map_add hf (off_smul hχ t0.le)]
  exact H t t0

theorem le_of_exceeds (hf : Off f) (H : ∀ E D, Off E → IsBump D → 0 < D 1 → Exceeds E f D → q ≤ κ E) : q ≤ κ f := by
  obtain ⟨χ, hχ, e⟩ := hf.exists_exceeds
  refine h.le_of_forall_add hf hχ fun t t0 => ?_
  obtain ⟨o, D, hD, pos, lt⟩ := e t t0
  exact H _ D o hD pos lt

theorem le_of_red_le (hf : Off f) (h0 : 0 ≤ q) (H : ∀ E D, Off E → IsBump D → 0 < D 1 → Exceeds E f D →
    ∃ᶠ d in atTop, ∃ S : (Pt K → ℝ) → G.Sub, IsCurve V Q d S ∧ (S E).red q ≤ (S D).red q) : q ≤ κ f :=
  h.le_of_exceeds hf fun E D o hD pos lt => h.le_of_germ o hD pos h0 (H E D o hD pos lt)

theorem triangle (n : ℕ) {f D : ℕ → Pt K → ℝ} (hE : Off E) (hf : ∀ i, Off (f i)) (hD : ∀ i, Off (D i))
    (anti : Antitone f) (mono : Monotone D) (last : f (n + 1) = 0) (first : D 0 = 0)
    (lt : ∀ i, Exceeds E (f i) (D i)) {q : Λ} (le : ∀ i ≤ n, q ≤ κ (D i) + κ (f (i + 1))) : q ≤ κ E := by
  refine (le_sup_left : q ≤ q ⊔ 0).trans (le_of_small h hE le_sup_right fun ε pos => frequently h ?_)
  have pos' : 0 < ε / (n + 1) := by positivity
  filter_upwards [(Finset.range (n + 1)).eventually_all.2 fun i _ => h.schwarz hE.1 (hf i) (hD i).1 (lt i) Q,
    (Finset.range (n + 1)).eventually_all.2 fun i _ => lengthMod_near h (hD i) pos'] with d sch near S hS
  filter_upwards [(Finset.range (n + 1)).eventually_all.2 fun i hi => near i hi hS] with ξ near
  have key := lengthMod_le_sum (A := S E) (B := S ξ) (q := q ⊔ 0) (T := fun i => S (D i)) (f := fun i => κ (f i))
    (g := fun i => κ (D i)) n (fun i j l => hS.anti (hD i).isDivisor (hD j).isDivisor (mono l))
    (by rw [first, hS.map_zero]) (fun i j l => kernel_mono h (hf j) (hf i) (anti l)) (fun i => h.nonneg (hf i))
    (fun i => h.nonneg (hD i)) (by rw [last, kernel_zero h]) (fun i hi => sch i (by simp; omega) hS)
    fun i hi => sup_le ((le i hi).trans (add_comm ..).le) (add_nonneg (h.nonneg (hf _)) (h.nonneg (hD i)))
  refine (mul_le_mul_of_nonneg_left key hS.pos.le).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_card_nsmul _ _ (ε / (n + 1) * deg ξ) fun i hi => ?_).trans (le_of_eq (by simp; field_simp))
  simpa using (abs_le.1 (near i hi _ (h.nonneg (hD i)))).2

end IsKernel

end FontaineMazurTheory.Local.Kernel
