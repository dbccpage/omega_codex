import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.ConverseTheorem.Landau

noncomputable section
namespace AutomorphicGLn.Converse.Error
open Metric Filter Topology ComplexConjugate Set
open Complex (I)
open Real (exp)

variable {f g u : ℂ → ℂ} {c s : ℂ} {r t B H H' M : ℝ} {Z : Multiset ℂ}

theorem norm_mul_pow_le (hr : 0 < r) (hf : DifferentiableOn ℂ f (closedBall c r))
    (h : ∀ s ∈ sphere c r, ‖f s‖ * (Z.map (‖s - ·‖)).prod ≤ M) : ‖f c‖ * r ^ Z.card ≤ M := by
  induction Z using Multiset.induction generalizing f with
  | empty =>
    simpa using Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hf.diffContOnCl_ball subset_rfl)
      (fun s hs => by simpa using h s (frontier_ball_subset_sphere hs)) (subset_closure (mem_ball_self hr))
  | cons a Z ih =>
    have := ih (f := fun s => f s * (r - conj (a - c) * (s - c) / r)) (hf.mul (by fun_prop)) fun s hs => by
      have n : ‖s - c‖ = r := mem_sphere_iff_norm.1 hs
      have e : r - conj (a - c) * (s - c) / r = conj (s - a) * (s - c) / r := by
        have x := Complex.conj_mul' (s - c)
        have : (r : ℂ) ≠ 0 := mod_cast hr.ne'
        simp only [n, map_sub] at x ⊢; field_simp; linear_combination -x
      simpa only [e, norm_mul, norm_div, Complex.norm_conj, n, Complex.norm_of_nonneg hr.le, mul_div_cancel_right₀ _ hr.ne',
        Multiset.map_cons, Multiset.prod_cons, mul_assoc] using h s hs
    simpa [abs_of_pos hr, pow_succ', mul_assoc] using this

theorem three_circles {a b R : ℝ} (ha : 0 < a) (hb : a < b) (hR : b < R) {C : ℝ} (hC : 0 ≤ C) :
    ∃ C', ∀ H ≥ 1, ∀ (f : ℂ → ℂ) (c), DifferentiableOn ℂ f (closedBall c R) → (∀ s ∈ closedBall c R, ‖f s‖ ≤ exp (2 * H)) →
      (∀ s ∈ closedBall c a, ‖f s‖ ≤ exp (-C' * H)) → ∀ s ∈ closedBall c b, ‖f s‖ ≤ exp (-C * H) := by
  have l := Real.log_lt_log ha hb
  have l' := Real.log_lt_log (ha.trans hb) hR
  obtain ⟨n, hn⟩ := exists_nat_ge ((C + 2) / (Real.log R - Real.log b))
  rw [div_le_iff₀ (by linarith)] at hn
  have hn' : C + 2 ≤ n * (Real.log R - Real.log a) := hn.trans (by gcongr)
  refine ⟨2 * n * (Real.log R - Real.log a), fun H hH f c hf big small s hs => ?_⟩
  rcases le_total (dist s c) a with i | i
  · exact (small s i).trans (by gcongr; linarith)
  have m := Nat.le_ceil H
  have m' : ⌈H⌉₊ ≤ 2 * H := by linarith [Nat.ceil_lt_add_one (zero_le_one.trans hH)]
  have e (z : ℂ) (hz : a ≤ dist z c) : ‖(z - c) ^ (n * ⌈H⌉₊)‖ = exp (n * ⌈H⌉₊ * Real.log (dist z c)) := by
    rw [← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (ha.trans_le hz), norm_pow, dist_eq_norm]
  have d : Continuous (dist · c) := by fun_prop
  have := Complex.norm_le_of_forall_mem_frontier_norm_le (U := (dist · c) ⁻¹' Icc a R) (z := s)
    (f := fun z => f z / (z - c) ^ (n * ⌈H⌉₊)) (C := exp (2 * H - n * ⌈H⌉₊ * Real.log R))
    ((isBounded_closedBall (x := c) (r := R)).subset fun _ h => h.2) (DifferentiableOn.diffContOnCl ?_) (fun z hz => ?_)
    (subset_closure ⟨i, le_trans hs hR.le⟩)
  · rw [norm_div, e s i, div_le_iff₀ (Real.exp_pos _)] at this
    grw [this, Real.log_le_log (ha.trans_le i) (mem_closedBall.1 hs), ← Real.exp_add, Real.exp_le_exp]
    nlinarith
  · rw [(isClosed_Icc.preimage d).closure_eq]
    exact (hf.mono fun _ h => h.2).div (by fun_prop) fun z hz => norm_pos_iff.1 (e z hz.1 ▸ Real.exp_pos _)
  · have hz := d.frontier_preimage_subset _ hz
    rw [frontier_Icc (by linarith)] at hz
    obtain hz | hz : dist z c = a ∨ dist z c = R := hz
    all_goals rw [norm_div, e z (by linarith), div_le_iff₀ (Real.exp_pos _), hz, ← Real.exp_add]
    · exact (small z hz.le).trans (Real.exp_le_exp.2 (by nlinarith))
    · simpa using big z hz.le

structure Near (r H t : ℝ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ f (closedBall (2 + t * I) (3 / 2 + 4 * r))
  bound : ∀ s ∈ closedBall (2 + t * I) (3 / 2 + 4 * r), ‖f s‖ ≤ exp H
  centre : 1 ≤ exp H * ‖f (2 + t * I)‖
  symm (s : ℂ) : |s.re - 1 / 2| < 4 * r → analyticOrderAt f (1 - conj s) = analyticOrderAt f s

theorem Near.mono (h : Near r H t f) (l : H ≤ H') : Near r H' t f :=
  { h with bound := fun s hs => (h.bound s hs).trans (by gcongr), centre := h.centre.trans (by gcongr) }

structure Split (r B t : ℝ) (f : ℂ → ℂ) (Z : Multiset ℂ) (u : ℂ → ℂ) : Prop where
  card : Z.card ≤ B
  symm : Z.map (1 - conj ·) = Z
  rest : ∀ s ∈ closedBall (1 / 2 + t * I) r, DifferentiableAt ℂ u s ∧ ‖u s‖ ≤ B
  lower : ∀ s ∈ closedBall (1 / 2 + t * I) r, (Z.map (‖s - ·‖)).prod ≤ exp B * ‖f s‖
  eq : ∀ s ∈ closedBall (1 / 2 + t * I) r, f s ≠ 0 → logDeriv f s = (Z.map fun ρ => (s - ρ)⁻¹).sum + u s

theorem reflect_line (t : ℝ) : 1 - conj (1 / 2 + t * I) = 1 / 2 + t * I := by simp [map_ofNat]; ring

theorem norm_reflect (s z : ℂ) : ‖1 - conj s - (1 - conj z)‖ = ‖s - z‖ := by
  rw [sub_sub_sub_cancel_left, ← map_sub, Complex.norm_conj, norm_sub_rev]

theorem reflect_mem : 1 - conj s ∈ closedBall (1 / 2 + t * I) r ↔ s ∈ closedBall (1 / 2 + t * I) r := by
  rw [mem_closedBall_iff_norm, mem_closedBall_iff_norm, ← norm_reflect s, reflect_line]

theorem small_subset {R : ℝ} (h : 3 / 2 + r ≤ R) : closedBall (1 / 2 + t * I) r ⊆ closedBall (2 + t * I) R :=
  closedBall_subset_closedBall' (by rw [dist_add_right, dist_eq_norm]; norm_num; linarith)

theorem norm_prod_sub (Z : Multiset ℂ) (s : ℂ) : ‖(Z.map (s - ·)).prod‖ = (Z.map (‖s - ·‖)).prod := by
  induction Z using Multiset.induction <;> simp [*]

theorem prod_norm_nonneg (Z : Multiset ℂ) (s : ℂ) : 0 ≤ (Z.map (‖s - ·‖)).prod := norm_prod_sub Z s ▸ norm_nonneg _

theorem far_zeros (hr : 0 < r) (h : ∀ ρ ∈ Z, r ≤ ‖s - ρ‖) : DifferentiableAt ℂ (fun s => (Z.map fun ρ => (s - ρ)⁻¹).sum) s ∧
    ‖(Z.map fun ρ => (s - ρ)⁻¹).sum‖ ≤ Z.card * r⁻¹ ∧ 1 ≤ exp (Z.card * r⁻¹) * (Z.map (‖s - ·‖)).prod := by
  induction Z using Multiset.induction with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.forall_mem_cons] at h
    obtain ⟨x, y, z⟩ := ih h.2
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons, Multiset.card_cons, Nat.cast_succ, add_one_mul]
    refine ⟨((differentiableAt_id.sub_const a).inv (norm_pos_iff.1 (hr.trans_le h.1))).add x,
      (norm_add_le_of_le (by rw [norm_inv]; exact inv_anti₀ hr h.1) y).trans_eq (add_comm _ _), ?_⟩
    have : 1 ≤ exp r⁻¹ * ‖s - a‖ := by
      grw [← h.1, ← Real.add_one_le_exp, add_mul, inv_mul_cancel₀ hr.ne']; linarith
    exact (one_le_mul_of_one_le_of_one_le z this).trans_eq (by rw [Real.exp_add]; ring)

theorem landau_lower {r' : ℝ} (h : IsLandau f c r' r B Z u) (hf : AnalyticOnNhd ℂ f (closedBall c r)) (l : r' < r) (two : r ≤ 2)
    (hs : s ∈ closedBall c r') : ‖f c‖ * (Z.map (‖s - ·‖)).prod ≤ exp (3 * B) * ‖f s‖ := by
  have hB : 0 ≤ B := (Nat.cast_nonneg _).trans h.card
  obtain ⟨g, hg, e, o, d⟩ := Landau.exists_factor hf Z (fun ρ m => ((h.mem ρ).1 m).1) fun ρ m => (h.count ρ m).ge
  have sub := closedBall_subset_closedBall (x := c) l.le
  have der (z) (hz : z ∈ closedBall c r') : HasDerivAt g (u z * g z) z := by
    have a := hg z (sub hz)
    have ne : g z ≠ 0 := a.analyticOrderAt_eq_zero.1 (ENat.add_right_injective_of_ne_top (n := Z.count z) (by simp)
      ((o z (sub hz)).symm.trans ((h.count z (sub hz)).trans (add_zero _).symm)))
    refine a.differentiableAt.hasDerivAt.congr_deriv ((div_eq_iff ne).1 ?_)
    refine tendsto_nhds_unique_of_eventuallyEq (l := 𝓝[≠] z) ((a.deriv.div a ne).continuousAt.mono_left nhdsWithin_le_nhds)
      ((h.analytic z (sub hz)).continuousAt.mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [nhdsWithin_le_nhds (closedBall_mem_nhds_of_mem (closedBall_subset_ball l hz)),
      nhdsNE_le_cofinite z Z.finite_toSet.compl_mem_cofinite] with w m n
    have n : f w ≠ 0 := fun e => n ((h.mem w).2 ⟨m, e⟩)
    exact add_left_cancel ((d w m n).symm.trans (h.eq w m n))
  have m {x : ℝ} (hx : x ∈ Icc 0 1) : s + x * (c - s) ∈ closedBall c r' :=
    (convex_closedBall c r').add_smul_sub_mem hs (mem_closedBall_self (dist_nonneg.trans hs)) hx
  have path {x : ℝ} (hx : x ∈ Icc 0 1) := ((der _ (m hx)).comp (x : ℂ) ((hasDerivAt_mul_const (c - s)).const_add s)).comp_ofReal
  have gr := norm_le_gronwallBound_of_norm_deriv_right_le (a := 0) (b := 1) (K := B * 2) (ε := 0)
    (fun _ hx => (path hx).continuousAt.continuousWithinAt) (fun _ hx => (path (Ico_subset_Icc_self hx)).hasDerivWithinAt) le_rfl
    (fun x hx => (norm_mul_le_of_le (norm_mul_le_of_le (h.bound _ (m (Ico_subset_Icc_self hx))) le_rfl)
      ((mem_closedBall_iff_norm'.1 (sub hs)).trans two)).trans_eq (by dsimp only [Function.comp]; ring)) 1 (by simp)
  have gr : ‖g c‖ ≤ ‖g s‖ * exp (B * 2) := by simpa [gronwallBound_ε0] using gr
  have p : (Z.map (‖c - ·‖)).prod ≤ exp B := by
    refine (Multiset.prod_map_le_prod_map₀ _ (fun _ => exp 1) (fun _ _ => norm_nonneg _) fun ρ m => ?_).trans ?_
    · linarith [mem_closedBall_iff_norm'.1 ((h.mem ρ).1 m).1, Real.add_one_le_exp 1]
    · simpa using h.card
  have := prod_norm_nonneg Z s
  grw [e c, e s, norm_mul, norm_mul, norm_prod_sub, norm_prod_sub, p, gr, show 3 * B = B + B * 2 by ring, Real.exp_add]
  exact le_of_eq (by ring)

theorem exists_split (hr : 0 < r) (hr' : r ≤ 1 / 8) : ∃ C > 0, ∀ H ≥ 1, ∀ t f, Near r H t f → ∃ Z u, Split r (C * H) t f Z u := by
  classical
  obtain ⟨C, hC, lan⟩ := landau (r' := 3 / 2 + 2 * r) (r := 3 / 2 + 3 * r) (R := 3 / 2 + 4 * r) (by positivity)
    (by linarith) (by linarith)
  refine ⟨2 * C * r⁻¹ + 6 * C + 1, by positivity, fun H hH t f n => ?_⟩
  obtain ⟨Z, u, h⟩ := lan f _ (2 * H) (by linarith) n.analytic (fun e => by simpa [e, not_le.2 one_pos] using n.centre) fun s hs => by
    grw [n.bound s hs, two_mul, Real.exp_add, mul_assoc, ← n.centre, mul_one]
  let p (ρ : ℂ) := ρ ∈ closedBall (1 / 2 + t * I) (2 * r)
  have card (q : ℂ → Prop) [DecidablePred q] : (Z.filter q).card ≤ C * (2 * H) :=
    (Nat.cast_le.2 (Multiset.card_le_card (Z.filter_le q))).trans h.card
  have far (s) (hs : s ∈ closedBall (1 / 2 + t * I) r) := far_zeros (s := s) (Z := Z.filter (¬p ·)) hr fun ρ m => by
    have : 2 * r < dist ρ (1 / 2 + t * I) := not_le.1 (Multiset.mem_filter.1 m).2
    linarith [dist_triangle ρ s (1 / 2 + t * I), mem_closedBall.1 hs, dist_eq_norm' ρ s]
  have p₁ : 0 ≤ C * H := by positivity
  have p₂ : 0 ≤ C * H * r⁻¹ := by positivity
  refine ⟨Z.filter p, fun s => ((Z.filter (¬p ·)).map fun ρ => (s - ρ)⁻¹).sum + u s, (card p).trans (by linarith), ?_,
    fun s hs => ⟨(far s hs).1.add (h.analytic s (small_subset (by linarith) hs)).differentiableAt, ?_⟩, fun s hs => ?_,
    fun s hs ne => ?_⟩
  · have i : Function.Involutive (1 - conj · : ℂ → ℂ) := fun _ => by simp
    refine Multiset.ext' (i.surjective.forall.2 fun ρ => ?_)
    rw [Multiset.count_map_eq_count' _ _ i.injective, Multiset.count_filter, Multiset.count_filter]
    refine if_ctx_congr reflect_mem.symm (fun m => Nat.cast_injective (R := ℕ∞) ?_) fun _ => rfl
    have m' := reflect_mem.1 m
    rw [← h.count _ (small_subset (by linarith) m), ← h.count _ (small_subset (by linarith) m'), n.symm]
    exact lt_of_le_of_lt (b := 2 * r) (by simpa using (Complex.abs_re_le_norm _).trans (mem_closedBall_iff_norm.1 m')) (by linarith)
  · grw [norm_add_le, (far s hs).2.1, card, h.bound s (small_subset (by linarith) hs)]; linarith
  · have l := landau_lower h (n.analytic.mono (closedBall_subset_closedBall (by linarith))) (by linarith) (by linarith)
      (small_subset (by linarith) hs)
    rw [← Z.filter_add_not p, Multiset.map_add, Multiset.prod_add] at l
    refine (le_mul_of_one_le_right (prod_norm_nonneg _ s) (one_le_mul_of_one_le_of_one_le n.centre (far s hs).2.2)).trans ?_
    refine le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_left l
      (show 0 ≤ exp H * exp ((Z.filter (¬p ·)).card * r⁻¹) by positivity)).trans ?_)
    grw [card, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    gcongr; linarith
  · rw [h.eq s (small_subset (by linarith) hs) ne, ← add_assoc, ← Multiset.sum_add, ← Multiset.map_add, Z.filter_add_not]

def twice (u : ℂ → ℂ) (s : ℂ) : ℂ := u s + conj (u (1 - conj s))

theorem twice_line (u : ℂ → ℂ) (t : ℝ) : twice u (1 / 2 + t * I) = (2 * (u (1 / 2 + t * I)).re : ℝ) := by
  rw [twice, reflect_line, Complex.add_conj]

namespace Split
variable (h : Split r B t f Z u)
include h

theorem prod_reflect (s : ℂ) : (Z.map (‖1 - conj s - ·‖)).prod = (Z.map (‖s - ·‖)).prod := by
  conv_lhs => rw [← h.symm]
  simp only [Multiset.map_map, Function.comp_def, norm_reflect]

theorem twice_eq (hs : s ∈ closedBall (1 / 2 + t * I) r) (ne : f s ≠ 0) (ne' : f (1 - conj s) ≠ 0) :
    twice (logDeriv f) s = twice u s := by
  have : conj (Z.map fun ρ => (1 - conj s - ρ)⁻¹).sum = -(Z.map fun ρ => (s - ρ)⁻¹).sum := by
    conv_lhs => rw [← h.symm]
    rw [← Multiset.sum_map_neg]
    simp [map_multiset_sum, neg_inv]
  rw [twice, twice, h.eq s hs ne, h.eq _ (reflect_mem.2 hs) ne', map_add, this]; ring

theorem re_eq (hr : 0 < r) (ne : f (1 / 2 + t * I) ≠ 0) : (logDeriv f (1 / 2 + t * I)).re = (u (1 / 2 + t * I)).re := by
  have := h.twice_eq (mem_closedBall_self hr.le) ne (by rwa [reflect_line])
  rw [twice_line, twice_line, Complex.ofReal_inj] at this; linarith

theorem differentiableOn : DifferentiableOn ℂ (twice u) (closedBall (1 / 2 + t * I) r) := fun s hs =>
  ((h.rest s hs).1.fun_add (by
    simpa [Function.comp_def] using
      ((h.rest _ (reflect_mem.2 hs)).1.hasDerivAt.comp_const_sub 1 (conj s)).conj_conj.differentiableAt)).differentiableWithinAt

theorem ne_zero (hs : s ∈ closedBall (1 / 2 + t * I) r) (ne : (Z.map (‖s - ·‖)).prod ≠ 0) : f s ≠ 0 :=
  fun e => ne (le_antisymm (by simpa [e] using h.lower s hs) (prod_norm_nonneg _ _))

end Split

theorem phase_bound (hr : 0 < r) (hr' : r ≤ 1 / 8) :
    ∃ C > 0, ∀ H ≥ 1, ∀ t f, Near r H t f → |(logDeriv f (1 / 2 + t * I)).re| ≤ C * H := by
  obtain ⟨C, hC, h⟩ := exists_split hr hr'
  refine ⟨C, hC, fun H hH t f n => ?_⟩
  obtain ⟨Z, u, h⟩ := h H hH t f n
  by_cases e : f (1 / 2 + t * I) = 0
  · rw [logDeriv_apply, e, div_zero, Complex.zero_re, abs_zero]; positivity
  · exact h.re_eq hr e ▸ (Complex.abs_re_le_norm _).trans (h.rest _ (mem_closedBall_self hr.le)).2

theorem phase_close (hr : 0 < r) (hr' : r ≤ 1 / 8) : ∃ C, ∀ H ≥ 1, ∀ t f g, Near r H t f → Near r H t g →
    (∀ s ∈ closedBall (2 + t * I) (1 / 4), ‖f s - g s‖ ≤ exp (-C * H)) → f (1 / 2 + t * I) ≠ 0 → g (1 / 2 + t * I) ≠ 0 →
    |(logDeriv f (1 / 2 + t * I)).re - (logDeriv g (1 / 2 + t * I)).re| ≤ exp (-H) := by
  obtain ⟨C, hC, split⟩ := exists_split hr hr'
  obtain ⟨C', three⟩ := three_circles (a := 1 / 4) (b := 3 / 2 + 2 * r) (R := 3 / 2 + 4 * r)
    (C := 2 * C + 2 + (2 * C + 4) * r⁻¹) (by norm_num) (by linarith) (by linarith) (by positivity)
  refine ⟨C', fun H hH t f g nf ng close nef neg => ?_⟩
  obtain ⟨Z, u, h⟩ := split H hH t f nf
  obtain ⟨Z', u', h'⟩ := split H hH t g ng
  have an := nf.analytic.sub ng.analytic
  replace close := three H hH (f - g) _ an.differentiableOn (fun s hs => (norm_sub_le_of_le (nf.bound s hs) (ng.bound s hs)).trans
    (by rw [two_mul, Real.exp_add]; nlinarith [Real.add_one_le_exp H])) close
  set ε := exp (-(2 * C + 2 + (2 * C + 4) * r⁻¹) * H) with hε
  have key (s) (hs : s ∈ closedBall (1 / 2 + t * I) r) (x : f s ≠ 0) (y : g s ≠ 0) : ‖logDeriv f s - logDeriv g s‖ *
      ((Z.map (‖s - ·‖)).prod * (Z'.map (‖s - ·‖)).prod) ≤ exp (C * H) * exp (C * H) * (ε / r * exp H + exp H / r * ε) := by
    have a : closedBall s r ⊆ closedBall (2 + t * I) (3 / 2 + 2 * r) :=
      (closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hs])).trans (small_subset le_rfl)
    have b := a.trans (closedBall_subset_closedBall (show _ ≤ 3 / 2 + 4 * r by linarith))
    have m := mem_closedBall_self (x := s) hr.le
    have d := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (an.differentiableOn.diffContOnCl_ball b)
      fun z hz => close z (a (sphere_subset_closedBall hz))
    have d' := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr (ng.analytic.differentiableOn.diffContOnCl_ball b)
      fun z hz => ng.bound z (b (sphere_subset_closedBall hz))
    have l := norm_sub_le_of_le (norm_mul_le_of_le d (ng.bound s (b m))) (norm_mul_le_of_le d' (close s (a m)))
    rw [deriv_sub (nf.analytic s (b m)).differentiableAt (ng.analytic s (b m)).differentiableAt,
      show (deriv f s - deriv g s) * g s - deriv g s * (f - g) s = (logDeriv f s - logDeriv g s) * f s * g s by
        simp only [logDeriv_apply, Pi.sub_apply]; field_simp; ring, norm_mul, norm_mul] at l
    grw [mul_le_mul (h.lower s hs) (h'.lower s hs) (prod_norm_nonneg _ _) (by positivity), ← l]
    exact le_of_eq (by ring)
  have top := norm_mul_pow_le (Z := Z + Z') (M := 4 * r⁻¹ * exp (C * H) * exp (C * H) * ε * exp H) hr
    (h.differentiableOn.fun_sub h'.differentiableOn) fun s hs => by
      have hs := sphere_subset_closedBall hs
      have hs' := reflect_mem.2 hs
      rw [Multiset.map_add, Multiset.prod_add]
      by_cases e : (Z.map (‖s - ·‖)).prod * (Z'.map (‖s - ·‖)).prod = 0
      · rw [e, mul_zero]; positivity
      obtain ⟨e, e'⟩ := mul_ne_zero_iff.1 e
      have x := h.ne_zero hs e
      have y := h'.ne_zero hs e'
      have x' := h.ne_zero hs' (by rwa [h.prod_reflect])
      have y' := h'.ne_zero hs' (by rwa [h'.prod_reflect])
      have l : ‖twice u s - twice u' s‖ ≤ ‖logDeriv f s - logDeriv g s‖ + ‖logDeriv f (1 - conj s) - logDeriv g (1 - conj s)‖ := by
        rw [← h.twice_eq hs x x', ← h'.twice_eq hs y y', twice, twice, add_sub_add_comm, ← map_sub]
        exact norm_add_le_of_le le_rfl (Complex.norm_conj _).le
      have k := add_le_add (key s hs x y) (key _ hs' x' y')
      rw [h.prod_reflect, h'.prod_reflect, ← add_mul] at k
      exact (mul_le_mul_of_nonneg_right l (mul_nonneg (prod_norm_nonneg _ _) (prod_norm_nonneg _ _))).trans (k.trans_eq (by ring))
  have one : 1 ≤ r ^ (Z + Z').card * exp ((C * H + C * H) * r⁻¹) := by
    grw [← add_le_add h.card h'.card, ← Nat.cast_add, ← Multiset.card_add, Real.exp_nat_mul, ← mul_pow]
    refine one_le_pow₀ ?_
    grw [← Real.add_one_le_exp, mul_add, mul_inv_cancel₀ hr.ne']; linarith
  rw [h.re_eq hr nef, h'.re_eq hr neg]
  calc _ ≤ ‖twice u (1 / 2 + t * I) - twice u' (1 / 2 + t * I)‖ * 1 := by
        rw [twice_line, twice_line, ← Complex.ofReal_sub, ← mul_sub, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_two, mul_one]
        exact le_mul_of_one_le_left (abs_nonneg _) one_le_two
    _ ≤ exp (4 * r⁻¹ * H) * exp (C * H) * exp (C * H) * ε * exp H * exp ((C * H + C * H) * r⁻¹) := by
        refine (mul_le_mul_of_nonneg_left one (norm_nonneg _)).trans ?_
        grw [← mul_assoc, top]
        gcongr ?_ * _ * _ * _ * _ * _
        nlinarith [Real.add_one_le_exp (4 * r⁻¹ * H), inv_pos.2 hr]
    _ = _ := by simp only [hε, ← Real.exp_add]; congr 1; ring

end AutomorphicGLn.Converse.Error
