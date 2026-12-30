import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Heart.Complexes.UnboundedComplexes
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Function.LocallyIntegrable

noncomputable section

namespace SteinbergRankThree.Picard.Slices.Cubes
open Triangles Filter Real MeasureTheory

def sinPosPart (t : ℝ) : ℝ := sin (max t 0)

def bump (t : ℝ) : ℝ := sinPosPart t + sinPosPart (t + π)

variable {t θ : ℝ}

theorem ramp_eq_zero_of_nonpos (h : t ≤ 0) : sinPosPart t = 0 := by simp [sinPosPart, h]
theorem ramp_eq_sin_of_nonneg (h : 0 ≤ t) : sinPosPart t = sin t := by simp [sinPosPart, h]

theorem sinPosPart_nonneg (h : t ≤ π) : 0 ≤ sinPosPart t := sin_nonneg_of_nonneg_of_le_pi (le_max_right ..) (max_le h pi_nonneg)

theorem bump_of_nonneg (h : 0 ≤ t) : bump t = 0 := by simp [bump, ramp_eq_sin_of_nonneg h, ramp_eq_sin_of_nonneg (add_nonneg h pi_nonneg)]

theorem bump_of_le (h : t + π ≤ 0) : bump t = 0 := by rw [bump, ramp_eq_zero_of_nonpos h, ramp_eq_zero_of_nonpos (by linarith [pi_pos]), add_zero]

theorem bump_nonneg (t) : 0 ≤ bump t := (le_total 0 t).elim (fun h => (bump_of_nonneg h).ge) fun h =>
  add_nonneg (sinPosPart_nonneg (h.trans pi_nonneg)) (sinPosPart_nonneg (by linarith))

theorem integrable_bump : Integrable bump := Continuous.integrable_of_hasCompactSupport (by unfold bump sinPosPart; fun_prop) <|
  .intro (isCompact_Icc (a := -π) (b := 0)) fun t n => (le_total 0 t).elim bump_of_nonneg fun h => bump_of_le (by grind)

theorem ramp_sin_convex {a b c : ℝ} (l : a ≤ b) (u : b ≤ c) (v : c ≤ a + π) : sin (c - a) * sinPosPart b ≤ sin (c - b) * sinPosPart a + sin (b - a) * sinPosPart c := by
  obtain h | h := le_total b 0
  · simpa [ramp_eq_zero_of_nonpos h, ramp_eq_zero_of_nonpos (l.trans h)] using
      mul_nonneg (sin_nonneg_of_nonneg_of_le_pi (x := b - a) (by linarith) (by linarith)) (sinPosPart_nonneg (t := c) (by linarith))
  have p : 0 ≤ sin (c - b) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have q : sin a ≤ sinPosPart a := (le_total 0 a).elim (fun k => (ramp_eq_sin_of_nonneg k).ge) fun k =>
    (sin_nonpos_of_nonpos_of_neg_pi_le k (by linarith)).trans (ramp_eq_zero_of_nonpos k).ge
  grw [← q, ramp_eq_sin_of_nonneg h, ramp_eq_sin_of_nonneg (h.trans u)]
  simp only [sin_sub]; linarith

def unitMass : ℝ := (∫ t, bump t) / 2

theorem unitMass_nonneg : 0 ≤ unitMass := div_nonneg (integral_nonneg bump_nonneg) zero_le_two

namespace Betti

variable {C : Type} [Triangles C] (B : Betti C) {A E Q : C}

theorem nonneg (n E) : 0 ≤ B.r n E := let ⟨_, h⟩ := B.long (tri_zero E); (h n).1.trans (h n).2.1

theorem r_eq_zero (T : Tri A E Q) {n} (a : B.r n A = 0) (q : B.r n Q = 0) : B.r n E = 0 := by
  obtain ⟨δ, h⟩ := B.long T
  linarith [(h n).1, (h (n - 1)).1, (h n).2.2, B.nonneg n E]

def Bdd (E : C) : Prop := ∀ᶠ n in cofinite, B.r n E = 0

def wt (w : ℤ → ℝ) (E : C) : ℝ := ∑' n, w n * B.r n E

theorem summable_mul {f : ℤ → ℝ} (h : ∀ᶠ n in cofinite, f n = 0) (w : ℤ → ℝ) : Summable fun n => w n * f n :=
  summable_of_ne_finset_zero (s := (eventually_cofinite.1 h).toFinset) (by simp +contextual)

theorem wt_congr {v w : ℤ → ℝ} (h : ∀ n, B.r n E ≠ 0 → v n = w n) : B.wt v E = B.wt w E := tsum_congr fun n => by grind

theorem wt_eq_zero {w : ℤ → ℝ} (h : ∀ n, B.r n E ≠ 0 → w n = 0) : B.wt w E = 0 := (B.wt_congr h).trans (by simp [wt])

theorem mul_wt (c : ℝ) (w E) : c * B.wt w E = B.wt (fun n => c * w n) E := by simp only [wt, mul_assoc, tsum_mul_left]

variable {B} (H : ∀ E, B.Bdd E)
include H

theorem wt_add (v w E) : B.wt v E + B.wt w E = B.wt (fun n => v n + w n) E := by
  simp only [wt, add_mul, (summable_mul (H E) v).tsum_add (summable_mul (H E) w)]

theorem wt_le (T : Tri A E Q) {w : ℤ → ℝ} (p : ∀ n, 0 ≤ w (n + 1) + w n) : B.wt w E ≤ B.wt w A + B.wt w Q := by
  obtain ⟨δ, h⟩ := B.long T
  have s := summable_mul (f := δ) ((H Q).mono fun n z => le_antisymm ((h n).2.1.trans z.le) (h n).1)
  have r E := (summable_mul (H E) w).hasSum
  have d : HasSum (fun n => w n * δ (n - 1)) (∑' n, w (n + 1) * δ n) :=
    (Equiv.addRight (1 : ℤ)).hasSum_iff.1 (by simpa [Function.comp_def] using (s fun n => w (n + 1)).hasSum)
  have a := hasSum_le (fun n => le_of_eq (by linear_combination w n * (h n).2.2)) (((r E).add (s w).hasSum).add d) ((r A).add (r Q))
  have b := ((s fun n => w (n + 1)).hasSum.add (s w).hasSum).nonneg fun n => by linarith [mul_nonneg (p n) (h n).1]
  unfold wt; linarith

def angles : Angles C where
  Z E := B.wt (fun n => cos (n * π)) E
  χ θ := B.wt fun n => sinPosPart (θ - n * π)
  Z_add {A E Q} T := by
    have h (c : ℝ) := wt_le H T (w := fun n => c * cos (n * π)) fun n => by push_cast; rw [add_one_mul, cos_add_pi]; linarith
    simp only [← mul_wt] at h
    rw [← Complex.ofReal_add, Complex.ofReal_inj]; linarith [h 1, h (-1)]
  χ_le T θ := wt_le H T fun n => (bump_nonneg (θ - (n + 1 : ℤ) * π)).trans_eq (by unfold bump; congr 2; push_cast; ring)
  χ_zero _ := B.wt_eq_zero fun n h => (h (B.r_zero n)).elim
  χ_shift θ E := .trans (tsum_congr fun n => by simp only [B.r_shift, Equiv.coe_addRight]; congr 2; push_cast; ring)
    ((Equiv.addRight (1 : ℤ)).tsum_eq _)
  convex E a b c l u v := by
    simp only [mul_wt, wt_add H]
    refine (summable_mul (H E) _).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right ?_ (B.nonneg ..)) (summable_mul (H E) _)
    simpa using ramp_sin_convex (a := a - n * π) (b := b - n * π) (c := c - n * π) (by linarith) (by linarith) (by linarith)
  χ_atBot E := ((eventually_cofinite.1 (H E)).eventually_all.2 fun n _ => eventually_le_atBot (n * π)).mono fun _ h =>
    B.wt_eq_zero fun n m => ramp_eq_zero_of_nonpos (sub_nonpos.2 (h n m))
  χ_atTop E := ((eventually_cofinite.1 (H E)).eventually_all.2 fun n _ => eventually_ge_atTop (n * π)).mono fun _ h => by
    rw [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_wt]
    exact B.wt_congr fun n m => by simp [ramp_eq_sin_of_nonneg (sub_nonneg.2 (h n m)), sin_sub]

theorem h_eq (t E) : (angles H).h t E = B.wt (fun n => bump (t - n * π)) E := (wt_add H ..).trans (by simp only [bump, add_sub_right_comm])

theorem above_eq_zero (h : ∀ n : ℤ, θ < n * π → B.r n E = 0) : (angles H).above θ E = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun t (m : θ < t) => (h_eq H ..).trans <|
    B.wt_eq_zero fun n z => bump_of_nonneg (by linarith [not_lt.1 (mt (h n) z)])

theorem below_eq_zero (h : ∀ n : ℤ, n * π < θ → B.r n E = 0) : (angles H).below θ E = 0 :=
  setIntegral_eq_zero_of_forall_eq_zero fun t (m : t < θ - π) => (h_eq H ..).trans <|
    B.wt_eq_zero fun n z => bump_of_le (by linarith [not_lt.1 (mt (h n) z)])

theorem mass_eq (E) : ∃ s, (angles H).mass E = unitMass * ∑ n ∈ s, B.r n E := by
  have e w : B.wt w E = ∑ n ∈ (eventually_cofinite.1 (H E)).toFinset, w n * B.r n E := tsum_eq_sum (by simp +contextual)
  refine ⟨(eventually_cofinite.1 (H E)).toFinset, ?_⟩
  simp only [Angles.mass, h_eq, e]
  rw [integral_finsetSum _ fun n _ => (integrable_bump.comp_sub_right _).mul_const _]
  simp only [integral_mul_const, integral_sub_right_eq_self, ← Finset.mul_sum, unitMass]; ring

theorem mass_eq_zero (h : ∀ n, B.r n E = 0) : (angles H).mass E = 0 := by simpa [h] using mass_eq H E

theorem Z_eq (h : ∀ n ≠ 0, B.r n E = 0) : (angles H).Z E = B.r 0 E :=
  congrArg Complex.ofReal ((tsum_eq_single 0 fun n z => by simp [h n z]).trans (by simp))

theorem hasCuts (h : ∀ m E, ∃ A Q, Tri A E Q ∧ ∀ n, (m < n → B.r n A = 0) ∧ (n ≤ m → B.r n Q = 0)) : (angles H).HasCuts := fun E θ ε p =>
  let ⟨A, Q, T, z⟩ := h ⌊θ / π⌋ E
  ⟨A, Q, T, (above_eq_zero H fun n l => (z n).1 (Int.floor_lt.2 ((div_lt_iff₀ pi_pos).2 (by linarith)))).trans_le p.le,
    (below_eq_zero H fun n l => (z n).2 (Int.le_floor.2 ((le_div_iff₀ pi_pos).2 (by linarith)))).trans_le p.le⟩

end Betti

end SteinbergRankThree.Picard.Slices.Cubes
