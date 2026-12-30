import Gln.GaussianModel.FormsAsCovers.NearClass.Archimedean.ClosedForms
import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.Polarisation.CoarsePolarisation

namespace FormsAsCovers.Near.Arch

open Filter Infinity.Norm
open Grand.Limit (Divisors DominatedSizeLE SizeLE IsConvex IsOperation)
open Infinity.Polar (large domLE_max domLE_min eventually_series summable_squares)

variable {P : Type} [Divisors P] {z W D f g : P → ℝ} {M : ℝ}

theorem domLE_sq (n : 0 ≤ z) (one : 1 ≤ M) (dz : DominatedSizeLE z M) (le : ∀ p, |f p| ≤ M) (d : DominatedSizeLE (z * f) M) : DominatedSizeLE (z * f ^ 2) (12 * M ^ 3) := by
  refine (IsOperation.dominatedSizeLE_sum (M := 2 * M ^ 2) (u := ![z * f, z]) (N := fun _ => M) (fun p => ⟨![2 * f p, -f p ^ 2], Fin.forall_fin_two.2 ⟨?_, ?_⟩,
    by simp; ring, fun q => ?_⟩) (by positivity) (Fin.forall_fin_two.2 ⟨d, dz⟩)).mono (by simp; linarith)
  · simp; nlinarith [le p]
  · simp only [Matrix.cons_val, abs_neg, abs_pow]; grw [le]; nlinarith
  · simp; linarith [mul_nonneg (show 0 ≤ z q from n q) (sq_nonneg (f p - f q))]

theorem domLE_mul (n : 0 ≤ z) (one : 1 ≤ M) (dz : DominatedSizeLE z M) (lf : ∀ p, |f p| ≤ M) (lg : ∀ p, |g p| ≤ M) (df : DominatedSizeLE (z * f) M) (dg : DominatedSizeLE (z * g) M) :
    DominatedSizeLE (z * f * g) (48 * M ^ 3) :=
  have sq {h} := domLE_sq (f := h) (M := M + M) n (by linarith) (dz.mono (by linarith))
  ((((sq (h := f + g) (fun p => (abs_add_le ..).trans (add_le_add (lf p) (lg p))) ((df.add dg).congr fun _ => (mul_add ..).symm)).sub
    (sq (h := f - g) (fun p => (abs_sub ..).trans (add_le_add (lf p) (lg p))) ((df.sub dg).congr fun _ => (mul_sub ..).symm))).const_mul 4⁻¹).congr
      fun p => by dsimp; ring).mono (by rw [abs_of_pos (by positivity)]; linarith)

theorem eventually_dominates {X : Type} {u : X → P → ℝ} {R S : X → ℝ} (pos : ∀ a, 0 < R a) (sum : Summable S) (h : ∀ a, DominatedSizeLE (u a) (R a * S a)) :
    ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Setup Y), (∀ u, u ∈ Y.Convex ↔ IsConvex u) → F.H = H → ∀ a, F.Dom (R a) (u a) := by
  choose J size dom using fun a => (((h a).const_mul (R a)⁻¹).mono (M' := S a) (by simp [abs_of_pos (pos a), (pos a).ne'])).2
  filter_upwards [eventually_series (fun a => (dom a).convex) size sum] with H x Y F hY e a
  have : F.Dom 1 ((R a)⁻¹ • u a) := by rw [Fibre.Dom, one_smul, e]; exact ⟨(hY _).2 ((dom a).mono (x a)).1, (hY _).2 ((dom a).mono (x a)).2⟩
  simpa [abs_of_pos (pos a), (pos a).ne'] using this.smul (R a)

theorem eventually_trim (n : 0 ≤ z) (pD : 0 ≤ D) (le : D ≤ W ⊔ 0) (one : 1 ≤ M) (dz : DominatedSizeLE z M) (dW : DominatedSizeLE W M) (dD : DominatedSizeLE D M)
    {e f w : ℕ → P → ℝ} {S : ℕ → ℝ} (big : ∀ i, 1 ≤ S i) (pe : ∀ i, 0 ≤ e i) (de : ∀ i, DominatedSizeLE (e i) (S i)) (lf : ∀ i p, |f i p| ≤ 1)
    (df : ∀ i, DominatedSizeLE (z * f i) (S i)) (same : ∀ i p, 0 < z p → 0 < e i p → f i p = w i p) :
    ∀ᶠ H in large P, ∀ {Y : Tests.Space P} (F : Setup Y), (∀ u, u ∈ Y.Convex ↔ IsConvex u) → F.z = z → F.H = H → ∀ l, ∃ d : F.coords,
      F.z * d.1 = trim F.z W D l ∧ Sized d ((l + 2) ^ 5) ∧
        ∀ i : ℕ, F.Dom ((i + 2) ^ 2 * S i ^ 3 * (l + 2) ^ 5) (trim F.z W D l * f i - w i * (trim F.z W D l ⊓ e i)) := by
  have pt l p : 0 ≤ trim z W D l p := le_min (pD p) (le_max_right ..)
  have up (l : ℕ) p : trim z W D l p ≤ (2 * l + 4) * z p := by
    have : 0 ≤ (2 * l + 4) * z p := mul_nonneg (by positivity) (n p)
    have x : D p ≤ max (W p) 0 := le p
    dsimp [trim]; generalize _ * z p = y at this; clear * - this x; grind
  have ratio {v : P → ℝ} (l : ℕ) (x : ∀ p, 0 ≤ v p) (y : ∀ p, v p ≤ trim z W D l p) : z * (v / z) = v ∧ ∀ p, |(v / z) p| ≤ 2 * l + 4 :=
    ⟨funext fun p => mul_div_cancel_of_imp' fun o => (x p).antisymm' (by simpa [o] using (y p).trans (up l p)),
      fun p => (abs_of_nonneg (div_nonneg (x p) (n p))).trans_le (div_le_of_le_mul₀ (n p) (by positivity) ((y p).trans (up l p)))⟩
  have dt (l : ℕ) : DominatedSizeLE (trim z W D l) (75 * M * (l + 2)) :=
    have : (0 : ℝ) ≤ l := l.cast_nonneg
    have x := ((dz.const_mul (2 * l + 4)).sub dW).mono (M' := 3 * M * (l + 2)) (by rw [abs_of_pos (by positivity)]; nlinarith)
    (domLE_min (dD.mono (by nlinarith)) (domLE_max x (.zero (by positivity)))).mono (by linarith)
  have large (l : ℕ) : M ≤ 75 * M * (l + 2) ∧ 2 * l + 4 ≤ 75 * M * (l + 2) := by have : (0 : ℝ) ≤ l := l.cast_nonneg; constructor <;> nlinarith
  have two (l : ℕ) : (2 : ℝ) ≤ l + 2 := by simp
  have own l := ratio l (pt l) fun _ => le_rfl
  have gap (i l : ℕ) : DominatedSizeLE (trim z W D l * f i - w i * (trim z W D l ⊓ e i)) (48 * (6 * (75 * M * (l + 2) * S i)) ^ 3) := by
    have x : 75 * M * (l + 2) ≤ 75 * M * (l + 2) * S i := le_mul_of_one_le_right (by positivity) (big i)
    have y : S i ≤ 75 * M * (l + 2) * S i := le_mul_of_one_le_left (zero_le_one.trans (big i)) (one.trans (large l).1)
    generalize 75 * M * (l + 2) * S i = B at x y
    obtain ⟨eq, le⟩ := ratio (v := trim z W D l - trim z W D l ⊓ e i) l (fun _ => sub_nonneg.2 (min_le_left ..)) fun p => sub_le_self _ (le_min (pt l p) (pe i p))
    have := large l; have := big i
    refine (domLE_mul n (by linarith) (dz.mono (by linarith)) (fun p => (le p).trans (by linarith)) (fun p => (lf i p).trans (by linarith))
      (by rw [eq]; exact (((dt l).mono x).sub (domLE_min ((dt l).mono x) ((de i).mono y))).mono (by linarith)) ((df i).mono (by linarith))).congr fun p => ?_
    rw [eq]
    obtain o | q := (show 0 ≤ z p from n p).eq_or_lt
    · simp [(pt l p).antisymm' (by simpa [← o] using up l p), show 0 ≤ e i p from pe i p]
    obtain o | r := (show 0 ≤ e i p from pe i p).eq_or_lt
    · simp [← o, pt]
    · dsimp; rw [same i p q r]; ring
  filter_upwards [eventually_dominates (R := fun l : ℕ => (l + 2) ^ 3) (fun _ => by positivity) (summable_squares.mul_left (75 * M))
      fun l => (dt l).mono (le_of_eq (by field_simp)),
    eventually_dominates (R := fun l : ℕ => (l + 2) ^ 5) (fun _ => by positivity) (summable_squares.mul_left (12 * (75 * M) ^ 3))
      fun l => (domLE_sq n (one.trans (large l).1) (dz.mono (large l).1) (fun p => ((own l).2 p).trans (large l).2) (by rw [(own l).1]; exact dt l)).mono
        (le_of_eq (by field_simp)),
    eventually_dominates (R := fun a : ℕ × ℕ => (a.1 + 2) ^ 2 * S a.1 ^ 3 * (a.2 + 2) ^ 5) (fun a => by have := big a.1; positivity)
      ((summable_squares.mul_of_nonneg summable_squares (fun _ => by positivity) fun _ => by positivity).mul_left (48 * (450 * M) ^ 3))
      fun a => (gap a.1 a.2).mono (le_of_eq (by field_simp; ring))] with H x₁ x₂ x₃
  rintro Y F hY rfl e l
  have o := one_le_two.trans (two l)
  have d₁ : F.Dom ((l + 2) ^ 5) (F.z * (trim F.z W D l / F.z)) := by rw [(own l).1]; exact (x₁ F hY e l).mono (pow_le_pow_right₀ o (by simp))
  exact ⟨⟨_, ⟨_, by positivity, (own l).2⟩, ⟨_, by positivity, d₁⟩, _, by positivity, x₂ F hY e l⟩, (own l).1,
    ⟨by positivity, fun p => ((own l).2 p).trans ((pow_le_pow_right₀ o (show 2 ≤ 5 by simp)).trans' (by nlinarith [two l])), d₁,
      (x₂ F hY e l).mono (le_self_pow₀ (one_le_pow₀ o) two_ne_zero)⟩, fun i => x₃ F hY e (i, l)⟩

end FormsAsCovers.Near.Arch
