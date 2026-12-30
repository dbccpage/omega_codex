import Mathlib

noncomputable section
namespace AutomorphicGLn.Converse
open Metric Filter Topology

structure IsLandau (f : ℂ → ℂ) (c : ℂ) (r' r B : ℝ) (Z : Multiset ℂ) (h : ℂ → ℂ) : Prop where
  mem (ρ) : ρ ∈ Z ↔ ρ ∈ closedBall c r ∧ f ρ = 0
  count : ∀ ρ ∈ closedBall c r, analyticOrderAt f ρ = Z.count ρ
  card : Z.card ≤ B
  analytic : AnalyticOnNhd ℂ h (closedBall c r)
  bound : ∀ s ∈ closedBall c r', ‖h s‖ ≤ B
  eq : ∀ s ∈ closedBall c r, f s ≠ 0 → logDeriv f s = (Z.map fun ρ => (s - ρ)⁻¹).sum + h s

namespace Landau
variable {f g : ℂ → ℂ} {c : ℂ} {r' r R M : ℝ}

theorem exists_factor {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (Z : Multiset ℂ) (hU : ∀ ρ ∈ Z, ρ ∈ U)
    (hZ : ∀ ρ ∈ U, Z.count ρ ≤ analyticOrderAt f ρ) :
    ∃ g, AnalyticOnNhd ℂ g U ∧ (∀ s, f s = (Z.map (s - ·)).prod * g s) ∧
      (∀ ρ ∈ U, analyticOrderAt f ρ = Z.count ρ + analyticOrderAt g ρ) ∧
      ∀ s ∈ U, f s ≠ 0 → logDeriv f s = (Z.map fun ρ => (s - ρ)⁻¹).sum + logDeriv g s := by
  induction Z using Multiset.induction_on with
  | empty => exact ⟨f, hf, by simp⟩
  | cons a Z ih =>
    obtain ⟨g, hg, e, o, d⟩ := ih (fun ρ h => hU ρ (by simp [h]))
      fun ρ h => le_trans (mod_cast Multiset.count_le_count_cons _ _ _) (hZ ρ h)
    have ha := hU a (by simp)
    have g0 : g a = 0 := by
      by_contra n
      have := hZ a ha
      rw [o a ha, (hg a ha).analyticOrderAt_eq_zero.2 n, add_zero, Multiset.count_cons_self, Nat.cast_le] at this
      omega
    have e' : g = (· - a) * dslope g a := funext fun s => by simpa [g0] using (sub_smul_dslope g a s).symm
    have hg' : AnalyticOnNhd ℂ (dslope g a) U := fun s hs => by
      obtain rfl | n := eq_or_ne s a
      · exact let ⟨p, hp⟩ := hg s hs; hp.has_fpower_series_dslope_fslope.analyticAt
      · refine AnalyticAt.congr ?_ (dslope_eventuallyEq_slope_of_ne g n).symm
        exact ((analyticAt_id.sub analyticAt_const).inv (sub_ne_zero.2 n)).smul ((hg s hs).sub analyticAt_const)
    generalize dslope g a = G at e' hg'
    subst e'
    refine ⟨G, hg', fun s => by simp [e]; ring, fun ρ h => ?_, fun s hs n => ?_⟩
    · rw [o ρ h, analyticOrderAt_mul (by fun_prop) (hg' ρ h)]
      obtain rfl | n := eq_or_ne ρ a <;> simp [*, add_assoc]
    · have n' := mul_ne_zero_iff.1 (right_ne_zero_of_mul (e s ▸ n))
      rw [d s hs n, logDeriv_mul (f := (· - a)) s n'.1 n'.2 (by fun_prop) (hg' s hs).differentiableAt]
      simp [logDeriv_apply]; ring

theorem exists_zeros (hr : 0 < r) (hR : r < R) (hM : 0 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (h1 : f c = 1)
    (hb : ∀ s ∈ closedBall c R, ‖f s‖ ≤ Real.exp M) : ∃ Z : Multiset ℂ, (∀ ρ ∈ Z, ρ ∈ closedBall c r) ∧
      (∀ ρ ∈ closedBall c r, analyticOrderAt f ρ = Z.count ρ) ∧ Z.card ≤ M / Real.log (R / r) := by
  have J := @AnalyticOnNhd.sum_divisor_le c r R (Real.exp M) f
  rw [abs_of_pos hr, abs_of_pos (hr.trans hR)] at J
  replace J := J hr hR (Real.one_le_exp hM) hf (by simp [h1]) fun z hz => hb z (sphere_subset_closedBall hz)
  replace hf := hf.mono (closedBall_subset_closedBall hR.le)
  set D := MeromorphicOn.divisor f (closedBall c r) with hD
  have fin := D.finiteSupport (isCompact_closedBall _ _)
  have cnt (ρ) : (∑ u ∈ fin.toFinset, Multiset.replicate (D u).toNat u).count ρ = (D ρ).toNat := by
    simp +contextual [Multiset.count_sum', Multiset.count_replicate]
  refine ⟨∑ u ∈ fin.toFinset, Multiset.replicate (D u).toNat u, fun ρ h => ?_, fun ρ h => ?_, ?_⟩
  · rw [← Multiset.count_pos, cnt] at h
    exact D.supportWithinDomain fun e => by simp [show D ρ = 0 from e] at h
  · have hc := mem_closedBall_self (x := c) hr.le
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (hf.analyticOrderAt_ne_top_of_isPreconnected
      (convex_closedBall _ _).isPreconnected hc h (by rw [(hf c hc).analyticOrderAt_eq_zero.2 (by simp [h1])]; simp))
    rw [cnt, hD, MeromorphicOn.divisor_apply hf.meromorphicOn h, (hf ρ h).meromorphicOrderAt_eq, ← hn]
    simp
  · rw [finsum_eq_sum _ fin, h1, norm_one, div_one, Real.log_exp] at J
    refine le_trans (le_of_eq ?_) J
    rw [← Int.cast_natCast, Multiset.card_sum, Nat.cast_sum]
    congr 1
    exact Finset.sum_congr rfl fun u _ => by
      rw [Multiset.card_replicate]; exact Int.toNat_of_nonneg (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hf u)

theorem norm_logDeriv_le (hr' : 0 ≤ r') (hr : r' < r) (hM : 0 < M) (hg : AnalyticOnNhd ℂ g (ball c r))
    (h0 : ∀ s ∈ ball c r, g s ≠ 0) (hb : ∀ s ∈ ball c r, ‖g s‖ ≤ Real.exp M * ‖g c‖) {s : ℂ} (hs : s ∈ closedBall c r') :
    ‖logDeriv g s‖ ≤ 8 * r / (r - r') ^ 2 * M := by
  have r0 := hr'.trans_lt hr
  have hc := mem_ball_self (x := c) r0
  obtain ⟨H, H0, hH⟩ := (hg.deriv.div hg h0).differentiableOn.isExactOn_ball.with_val_at c 0
  have dH : DifferentiableOn ℂ H (ball c r) := fun z hz => (hH z hz).differentiableAt.differentiableWithinAt
  have re (z) (hz : z ∈ ball c r) : (H z).re ≤ M := by
    have d (z) (hz : z ∈ ball c r) : HasDerivAt (fun z => g z / Complex.exp (H z)) 0 z := by
      refine ((hg z hz).differentiableAt.hasDerivAt.fun_div (hH z hz).cexp (Complex.exp_ne_zero _)).congr_deriv ?_
      have := h0 z hz
      field_simp; ring
    have e := isOpen_ball.is_const_of_deriv_eq_zero (convex_ball c r).isPreconnected
      (fun z hz => (d z hz).differentiableAt.differentiableWithinAt) (fun z hz => (d z hz).deriv) hz hc
    rw [H0, Complex.exp_zero, div_one, div_eq_iff (Complex.exp_ne_zero _), mul_comm] at e
    have := hb z hz
    rwa [e, norm_mul, mul_le_mul_iff_left₀ (norm_pos_iff.2 (h0 c hc)), Complex.norm_exp, Real.exp_le_exp] at this
  have d0 := sub_pos.2 hr
  rw [mem_closedBall] at hs
  have sub : closedBall s ((r - r') / 2) ⊆ ball c r := closedBall_subset_ball' (by linarith)
  rw [logDeriv_apply, ← (hH s (hs.trans_lt hr)).deriv]
  refine (Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (C := 2 * M * r / ((r - r') / 2)) (half_pos d0)
    (dH.diffContOnCl_ball sub) fun z hz => ?_).trans (le_of_eq (by field_simp; ring))
  have maps : Set.MapsTo (· + c) (ball 0 r) (ball c r) := fun z hz => by simpa using hz
  have le : ‖z - c‖ ≤ (r - r') / 2 + r' := by rw [← dist_eq_norm]; linarith [dist_triangle z s c, mem_sphere.1 hz]
  have := Complex.borelCaratheodory_zero (z := z - c) hM (dH.comp (by fun_prop) maps) (fun z hz => re _ (maps hz)) r0
    (mem_ball_zero_iff.2 (by linarith)) (by simp [H0])
  rw [Function.comp_apply, sub_add_cancel] at this
  refine this.trans ?_
  gcongr <;> linarith

theorem of_eq_one (hr' : 0 ≤ r') (hr : r' < r) (hR : r < R) : ∃ C > 0, ∀ (f : ℂ → ℂ) (c : ℂ) (M : ℝ), 0 < M →
    AnalyticOnNhd ℂ f (closedBall c R) → f c = 1 → (∀ s ∈ closedBall c R, ‖f s‖ ≤ Real.exp M) →
    ∃ Z h, IsLandau f c r' r (C * M) Z h := by
  have r0 := hr'.trans_lt hr
  have d0 := sub_pos.2 hR
  have l0 : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div r0).2 hR)
  set a := r / (R - r) with ha
  set b := 1 + a / Real.log (R / r) with hb'
  refine ⟨max (Real.log (R / r))⁻¹ (8 * r / (r - r') ^ 2 * b), by positivity, fun f c M hM hf h1 hb => ?_⟩
  obtain ⟨Z, hZ, cnt, card⟩ := exists_zeros r0 hR hM.le hf h1 hb
  have sub := closedBall_subset_closedBall (x := c) hR.le
  obtain ⟨g, hg, e, o, d⟩ := exists_factor hf Z (fun ρ h => sub (hZ ρ h)) fun ρ _ => by
    by_cases h : ρ ∈ Z
    exacts [(cnt ρ (hZ ρ h)).ge, by simp [h]]
  have g0 (s) (hs : s ∈ closedBall c r) : g s ≠ 0 := by
    have := (cnt s hs).symm.trans (o s (sub hs))
    exact (hg s (sub hs)).analyticOrderAt_eq_zero.1 (WithTop.add_left_cancel (ENat.natCast_ne_top _) (this.symm.trans (add_zero _).symm))
  have edge (s) (hs : s ∈ sphere c R) (W : Multiset ℂ) (hW : ∀ ρ ∈ W, ρ ∈ closedBall c r) :
      ‖(W.map (c - ·)).prod‖ ≤ Real.exp (W.card * a) * ‖(W.map (s - ·)).prod‖ := by
    induction W using Multiset.induction_on with
    | empty => simp
    | cons ρ W ih =>
      have h : dist ρ c ≤ r := hW ρ (by simp)
      have : ‖c - ρ‖ ≤ Real.exp a * ‖s - ρ‖ := calc
        _ ≤ a * (R - r) := by rwa [ha, div_mul_cancel₀ _ d0.ne', ← dist_eq_norm']
        _ ≤ _ := by
          rw [← dist_eq_norm]; gcongr
          · linarith [Real.add_one_le_exp a]
          · linarith [dist_triangle s ρ c, mem_sphere.1 hs]
      simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, Nat.cast_succ, add_one_mul, Real.exp_add]
      grw [this, ih fun ρ h => hW ρ (by simp [h])]
      exact le_of_eq (by ring)
  have bound (s) (hs : s ∈ closedBall c R) : ‖g s‖ ≤ Real.exp (b * M) * ‖g c‖ := by
    have R0 := (r0.trans hR).ne'
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hg.differentiableOn.diffContOnCl_ball le_rfl)
      (fun z hz => ?_) (by rwa [closure_ball _ R0])
    rw [frontier_ball _ R0] at hz
    calc ‖g z‖ = ‖f c‖ * ‖g z‖ := by simp [h1]
      _ ≤ Real.exp (Z.card * a) * ‖f z‖ * ‖g c‖ := by
        rw [e, e, norm_mul, norm_mul]; grw [edge z hz Z hZ]; exact le_of_eq (by ring)
      _ ≤ Real.exp (M / Real.log (R / r) * a) * Real.exp M * ‖g c‖ := by gcongr; exact hb z (sphere_subset_closedBall hz)
      _ = _ := by rw [← Real.exp_add, hb']; ring_nf
  refine ⟨Z, logDeriv g, fun ρ => ?_, cnt, ?_, (hg.mono sub).deriv.div (hg.mono sub) g0, fun s hs => ?_, fun s hs => d s (sub hs)⟩
  · refine ⟨fun h => ⟨hZ ρ h, by simp [e, sub_eq_zero, h]⟩, fun h => by simpa [e, sub_eq_zero, g0 ρ h.1] using h.2⟩
  · grw [card, ← le_max_left, div_eq_inv_mul]
  · grw [← le_max_right, mul_assoc]
    exact norm_logDeriv_le hr' hr (by positivity) (hg.mono (ball_subset_closedBall.trans sub))
      (fun s h => g0 s (ball_subset_closedBall h)) (fun s h => bound s (sub (ball_subset_closedBall h))) hs

end Landau

theorem landau {r' r R : ℝ} (hr' : 0 ≤ r') (hr : r' < r) (hR : r < R) : ∃ C > 0, ∀ (f : ℂ → ℂ) (c : ℂ) (M : ℝ), 0 < M →
    AnalyticOnNhd ℂ f (closedBall c R) → f c ≠ 0 → (∀ s ∈ closedBall c R, ‖f s‖ ≤ Real.exp M * ‖f c‖) →
    ∃ Z h, IsLandau f c r' r (C * M) Z h := by
  obtain ⟨C, C0, H⟩ := Landau.of_eq_one hr' hr hR
  refine ⟨C, C0, fun f c M hM hf h0 hb => ?_⟩
  obtain ⟨Z, h, L⟩ := H (f * fun _ => (f c)⁻¹) c M hM (hf.mul analyticOnNhd_const) (by simp [h0]) fun s hs => by
    simpa [mul_inv_le_iff₀ (norm_pos_iff.2 h0)] using hb s hs
  refine ⟨Z, h, fun ρ => by simp [L.mem, h0], fun ρ hρ => ?_, L.card, L.analytic, L.bound, fun s hs n => ?_⟩
  · rw [← L.count ρ hρ, analyticOrderAt_mul (hf ρ (closedBall_subset_closedBall hR.le hρ)) analyticAt_const,
      analyticAt_const.analyticOrderAt_eq_zero.2 (inv_ne_zero h0), add_zero]
  · exact (logDeriv_mul_const s _ (inv_ne_zero h0)).symm.trans (L.eq s hs (by simp [n, h0]))

end AutomorphicGLn.Converse
