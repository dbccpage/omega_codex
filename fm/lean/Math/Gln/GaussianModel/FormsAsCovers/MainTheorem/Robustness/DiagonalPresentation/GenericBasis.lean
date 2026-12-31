import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.DiagonalPresentation.ScalarsToMatrices

noncomputable section
namespace FormsAsCovers.Summit.Robustness.Slow
open GaussianFoundations GaussianFoundations.Laurent Filter Topology Grand FormsAsCovers.Blur FormsAsCovers.Blur.ModuleRanks FormsAsCovers.Blur.Diagonal FormsAsCovers.Blur.Image Square
open QuaternionForms hiding red ulim
open Grand.Variety (ev od late norm_hom)
open GaussianFoundations.TestsBoundedBy (even odd)
open scoped ENNReal NNReal

variable {R ι : Type} [Sections R] [Fintype ι] {E : ι → ι → R} {j : ℕ}

theorem le_of_powers {a b : ℝ} {d : ℕ} (x y : ℝ) (h : ∀ᶠ t : ℚ in atTop, a * (t + x) ^ d ≤ b * (t + y) ^ d) : a ≤ b := by
  have up := tendsto_ratCast_atTop_iff (R := ℝ) |>.2 tendsto_id
  have lim (a x : ℝ) : Tendsto (fun t : ℚ => a * (1 + x / t) ^ d) atTop (𝓝 a) := by simpa using (((up.const_div_atTop x).const_add 1).pow d).const_mul a
  refine le_of_tendsto_of_tendsto (lim a x) (lim b y) ((h.and (up.eventually_gt_atTop 0)).mono fun t ⟨l, (p : (0 : ℝ) < t)⟩ => ?_)
  simp only [one_add_div p.ne', div_pow, ← mul_div_assoc]; gcongr

theorem exists_inside {α : Type} [MulAction Laurent.Sym α] [Nominal α] {Z} {x : α} (l : Lies Z x) (big : ∀ s, odd s ∈ Z) : ∃ J, move J x = x ∧ ∀ y : R, Lies Z (moveHom J y) := by
  classical
  obtain ⟨T, sub, c, l⟩ := l.exists_countable
  obtain ⟨j, off⟩ := exists_sites_embedding (c.preimage odd.injective)
  obtain ⟨J, e⟩ : ∃ J : Site ↪ Site, ∀ s, J s = if s ∈ T then s else odd (j (0, s)) := by
    refine ⟨⟨fun s => if s ∈ T then s else odd (j (0, s)), fun s t e => ?_⟩, fun _ => rfl⟩
    dsimp only at e; split_ifs at e with a b b
    exacts [e, (off _ (e ▸ a : odd _ ∈ T)).elim, (off _ (e ▸ b : odd _ ∈ T)).elim, by simpa using e]
  exact ⟨J, move_eq_self _ l (by simp +contextual [e]), fun y => (lies_move _ (Nominal.lies y)).mono (by rintro _ ⟨s, -, rfl⟩; rw [e]; split_ifs with m; exacts [sub m, big _])⟩

theorem rank_dvd {a b : R} : a ∣ b → ‖b‖ ≤ ‖a‖ | ⟨_, e⟩ => e ▸ Laurent.rank_mul_le_left ..

theorem exists_left {p z : R} (i : p * p = p) (l : ‖p‖ ≤ ‖z * p‖) : ∃ y, y * (z * p) = p ∧ p * y = y := by
  obtain ⟨r, e⟩ := OpField.regular (z * p)
  have x : z * p * p = z * p := by rw [mul_assoc, i]
  generalize z * p = z at *
  have a : p * (p * r * z) = p * r * z := by simp only [← mul_assoc, i]
  have b : p * r * z * p = p * r * z := by rw [mul_assoc, x]
  have c : z * (p * r * z) = z := by simp only [← mul_assoc, x, e]
  have d : p * r * z * (p * r * z) = p * r * z := by rw [mul_assoc, c]
  refine ⟨p * r, ?_, by rw [← mul_assoc, i]⟩
  generalize p * r * z = f at *
  have := Laurent.rank_add (f := p - f) d (by simp [mul_sub, sub_mul, *]) (by simp [mul_sub, *]) (by simp [sub_mul, *])
  rw [add_sub_cancel] at this
  exact (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith [c ▸ Laurent.rank_mul_le_right z f]))).symm

variable (E) in
def amplify (o : ι) (z : R) : R := ∑ i, E i o * z * E o i

theorem amplify_mul [DecidableEq ι] (units : Hall.IsUnits E) (o z a b) : amplify E o z * E a b = E a o * z * E o b ∧ E a b * amplify E o z = E a o * z * E o b := by
  constructor
  · simp [amplify, Finset.sum_mul, mul_assoc, units.mul]
  · simp [amplify, Finset.mul_sum, ← mul_assoc, units.mul]

variable {K : Type} [OpField K] (κ : K →ₒ R) (onto : ∀ c ∈ consts R, c ∈ Set.range κ)
include onto

theorem exists_const (z : R) : ∃ c, ‖c‖ = ‖z‖ ∧ c * c = c ∧ z * κ c ∣ z := by
  obtain ⟨y, e⟩ := OpField.regular z
  obtain ⟨c, m, small, u, eu⟩ := exists_complete (1 - y * z)
  obtain ⟨c, rfl⟩ := onto c m
  obtain ⟨b, eb⟩ := OpField.regular c
  have k : z = z * κ (c * b) * (κ c * u⁻¹.1) := by rw [← mul_assoc, mul_assoc z, ← map_mul, eb, Units.eq_mul_inv_iff_mul_eq, eu, mul_add, mul_sub, ← mul_assoc, e]; simp
  rw [rank_one_sub (by rw [mul_assoc, ← mul_assoc z, e]), κ.rank_map] at small
  exact ⟨_, le_antisymm (by linarith [Laurent.rank_mul_le_right y z, Laurent.rank_mul_le_left c b]) ((congrArg _ k).trans_le ((rank_mul_le_mid ..).trans (κ.rank_map _).le)),
    by rw [← mul_assoc, eb], _, k⟩

theorem exists_source {z : R} (e : K) (l : ‖z‖ ≤ ‖e‖) : ∃ c, z * κ c * κ e ∣ z := by
  obtain ⟨c, n, -, d⟩ := exists_const κ onto z
  obtain ⟨a, b, rfl⟩ := Laurent.exists_factor (n.trans_le l)
  exact ⟨a, .trans ⟨κ b, by simp [mul_assoc]⟩ d⟩

theorem exists_pair (a z : R) : ∃ c c', a * κ c + z * κ c' ∣ a ∧ a * κ c + z * κ c' ∣ z := by
  obtain ⟨y, ey⟩ := OpField.regular a
  obtain ⟨c, n, i, k, ek⟩ := exists_const κ onto a
  obtain ⟨c', k', ek'⟩ := exists_source κ onto (z := (1 - a * y) * z) (1 - c) <| (Laurent.rank_mul_le_left ..).trans <| by
    rw [rank_one_sub (by rw [← mul_assoc, ey]), rank_one_sub i]; linarith [rank_dvd ⟨a, ey.symm⟩]
  refine ⟨c, c' * (1 - c), ?_⟩
  replace i := congrArg κ i
  simp only [map_mul, map_sub, map_one] at i ek' ⊢; generalize κ c = p, κ c' = q at *
  have one : a * p + z * (q * (1 - p)) ∣ a := ⟨p * k, by rw [← mul_assoc]; simpa [add_mul, mul_assoc _ _ p, sub_mul, i] using ek⟩
  have two : a * p + z * (q * (1 - p)) ∣ z * q * (1 - p) * k' := .mul_right ⟨1 - p, by simp [add_mul, mul_assoc, sub_mul, mul_sub, i]⟩ _
  refine ⟨one, (dvd_add two (one.mul_right (y * (z - z * q * (1 - p) * k')))).trans (dvd_of_eq ?_)⟩
  linear_combination (norm := noncomm_ring) -ek'

theorem exists_row (f : ι → R) : ∃ c : ι → K, ∀ i, ∑ l, f l * κ (c l) ∣ f i := by
  classical
  suffices ∀ s : Finset ι, ∃ c : ι → K, ∀ i ∈ s, ∑ l, f l * κ (c l) ∣ f i by simpa using this .univ
  refine Finset.cons_induction ⟨0, by simp⟩ fun i s _ ⟨z, d⟩ => ?_
  obtain ⟨c, c', a, b⟩ := exists_pair κ onto (f i) (∑ l, f l * κ (z l))
  refine ⟨fun l => (if l = i then c else 0) + z l * c', ?_⟩
  simpa [mul_add, Finset.sum_add_distrib, apply_ite κ, Finset.sum_mul, mul_assoc] using And.intro a fun i m => b.trans (d i m)

theorem exists_amplify [DecidableEq ι] (units : Hall.IsUnits E) {o} (const : E o o ∈ consts R) (z : R) : ∃ c, 1 - ‖amplify E o (z * κ c)‖ ≤ Fintype.card ι * (1 - ‖z‖) := by
  obtain ⟨y, e⟩ := OpField.regular z
  obtain ⟨p, ep⟩ := onto _ const
  obtain ⟨c, k, ek⟩ := ep ▸ exists_source κ onto (z := κ p * z) p ((Laurent.rank_mul_le_left ..).trans (κ.rank_map _).le)
  have : 1 - amplify E o (z * κ c) * amplify E o (k * y) = amplify E o (1 - z * y) := by
    rw [amplify.eq_1 E o (k * y), Finset.mul_sum]; nth_rw 1 [← units.sum]; rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := congrArg (E i o * ·) ek
    simp only [← mul_assoc, (amplify_mul units ..).1, units.mul, ↓reduceIte, mul_sub, sub_mul, mul_one] at this ⊢; rw [← this]
  refine ⟨c, le_trans ?_ (this ▸ (norm_sum_le_of_le _ fun i _ => rank_mul_le_mid (E i o) (1 - z * y) (E o i)).trans ?_ : ‖1 - amplify E o (z * κ c) * amplify E o (k * y)‖ ≤ _)⟩
  · grw [← norm_sub_norm_le, norm_one, Laurent.rank_mul_le_left]
  · rw [Finset.sum_const, nsmul_eq_mul, rank_one_sub (by rw [← mul_assoc, e]), Finset.card_univ]; gcongr; exact rank_dvd ⟨z, e.symm⟩

theorem exists_basis {g u : R} (large : ∀ y, y ∣ g → y ∣ u → ‖g‖ + (j + 1 : ℝ)⁻¹ ≤ ‖y‖) :
    ∃ (E : Fin (j + 1) → Fin (j + 1) → K) (L : R), Hall.IsUnits E ∧ κ (E 0 0) * L = L ∧ L * u * κ (E 0 0) = κ (E 0 0) ∧ L * g = 0 := by
  obtain ⟨x, e⟩ := OpField.regular g
  obtain ⟨y, a, b, small⟩ := Variety.exists_gcd g ((1 - g * x) * u)
  replace large := large y ⟨_, a.symm⟩ (by simpa [sub_mul] using dvd_add (Dvd.intro _ b) (((Dvd.intro _ a).mul_right x).mul_right u))
  obtain ⟨E, units, -⟩ := Models.exists_units (OpHom.id K) (Fin (j + 1)) ∅ Set.finite_empty
  have idem : E 0 0 * E 0 0 = E 0 0 := by simp [units.mul]
  obtain ⟨k, k', ek⟩ := Laurent.exists_factor (x := κ (E 0 0)) (y := (1 - g * x) * u) (by rw [κ.rank_map, norm_unit units, Fintype.card_fin]; push_cast; linarith)
  set z := κ (E 0 0) * (k * ((1 - g * x) * u)) with ez
  have rank : ‖z‖ = ‖κ (E 0 0)‖ := (Laurent.rank_mul_le_left ..).antisymm (rank_dvd ⟨k', by rw [mul_assoc, ek, ← map_mul, idem]⟩)
  obtain ⟨p, n, i, d⟩ := exists_const κ onto z
  obtain ⟨_, ⟨θ, rfl⟩, conj⟩ := Laurent.exists_conjugate i idem (n.trans (rank.trans (κ.rank_map _)))
  replace conj : θ.1 * E 0 0 * θ⁻¹.1 = p := by simp [← conj]
  obtain ⟨l, el, pl⟩ := exists_left (p := κ p) (by rw [← map_mul, i]) (((κ.rank_map _).trans n).trans_le (rank_dvd d))
  refine ⟨fun a b => θ.1 * E a b * θ⁻¹.1, l * (κ (E 0 0) * (k * (1 - g * x))), map_units units (MulSemiringAction.toRingHom _ _ (ConjAct.toConjAct θ)),
    ?_, ?_, by simp [mul_assoc, sub_mul, ← mul_assoc g, e]⟩ <;> dsimp only <;> rw [conj]
  · rw [← mul_assoc, pl]
  · simpa only [ez, mul_assoc] using el

end FormsAsCovers.Summit.Robustness.Slow
