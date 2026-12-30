import Gln.GaussianModel.Foundations.SlidingFunctions.Box.Means

noncomputable section
namespace GaussianFoundations.SlidingFunctions.Box
open GaussianFoundations.Flag GaussianFoundations.Motives Filter Topology MeasureTheory Set Real
open Integers (PrimePlace placesOver window)
variable {L : Lin} [World L] [Sheaves L] [Places L] {D : PrimeDivisors L Nat.Primes} {Z : Flow} (T : Tower D Z) {m : Z → L.SubspaceFlag} {k : ℕ} {a η ξ : ℝ}

abbrev slice (Z : Flow) (k i : ℕ) : Set Z := Z.pos ⁻¹' Ico (i / k) ((i + 1) / k)

theorem measurableSet_slice (Z k i) : MeasurableSet (slice Z k i) := Z.measurable_pos measurableSet_Ico

theorem sum_slice (p : 0 < k) {f : Z → ℝ} {ζ} (h : f ζ ≠ 0 → Z.pos ζ ∈ Ico 0 1) : ∑ i ∈ .range k, (f ζ - (slice Z k i)ᶜ.indicator f ζ) = f ζ := by
  by_cases e : f ζ = 0
  · simp [indicator, e]
  have q : (0 : ℝ) < k := mod_cast p
  have this (i) : ζ ∈ slice Z k i ↔ ⌊Z.pos ζ * k⌋₊ = i := by simp [Nat.floor_eq_iff (mul_nonneg (h e).1 q.le), div_le_iff₀ q, lt_div_iff₀ q]
  simp only [indicator, mem_compl_iff, this, ite_not, sub_ite, sub_self, sub_zero]
  simp [Nat.floor_lt' p.ne', mul_lt_of_lt_one_left q (h e).2]

theorem total_slice : ∃ C > 0, ∀ {m : Z → L.SubspaceFlag} {B}, (∀ ζ, ‖m ζ‖ ≤ B) → ∀ k i z,
    T.total (fun ζ => d2 (m ζ) ((slice Z k i)ᶜ.indicator m ζ)) z ≤ B * ((k : ℝ)⁻¹ + C * exp (-Z.pos z / 4)) := by
  refine (weights_interval D).imp fun C ⟨C0, h⟩ => ⟨C0, fun {m B} b k i z => (T.total_le_weights (B := B) (a := i / k) (b := (i + 1) / k) (fun ζ => ?_)
    (fun ζ n => Ico_subset_Icc_self (by_contra fun k => n (by rw [indicator_of_mem k, d2_self]))) z).trans ?_⟩
  all_goals have := (Flag.norm_nonneg _).trans (b 1)
  · rw [abs_of_nonneg (d2_nonneg ..), indicator]; split_ifs <;> simp [*]
  · gcongr; refine (sub_le_iff_le_add'.1 (le_of_abs_le (h _ _ _ (by gcongr; simp) Ioo_subset_Icc_self le_rfl))).trans (add_le_add (by simp [add_div]) ?_)
    gcongr; simp; positivity

variable [Averaging L]

theorem height_le_cuts (M : Marked m) (p : 0 < k) (s : ∀ ζ, m ζ ≠ 0 → Z.pos ζ ∈ Ico 0 1) (t z)
    (b : ∀ i, T.total (fun ζ => d2 (m ζ) ((slice Z k i)ᶜ.indicator m ζ)) z ≤ a) :
    2 * (‖T.avg m t z‖ ^ 2 + (T.avg m t z).height.toReal / exp (Z.pos z - t)) ≤
      ∑ i ∈ .range k, (‖T.avg m t z‖ ^ 2 - ‖T.avg ((slice Z k i)ᶜ.indicator m) t z‖ ^ 2 + a ^ 2) := by
  have M' (i) := M.indicator (measurableSet_slice Z k i).compl
  have this (y) : ∑ i ∈ .range k, (T.resp m t z y - T.resp ((slice Z k i)ᶜ.indicator m) t z y) = T.resp m t z y := by
    have I {m} (M : Marked m) := T.integrable_resp M z y (a := fun ω => D.thick 1 (Z.pos z - t - log ω.1) ω)
    simp only [Frobenius.resp, ← integral_sub (I M) (I (M' _))]
    rw [← integral_finsetSum _ fun i _ => (I M).sub' (I (M' i))]; congr 1; ext ω
    refine .trans ?_ (sum_slice p (f := fun ζ => response ω.2 (D.thick 1 (Z.pos z - t - log ω.1) ω) (m ζ) y) fun h => s _ fun e => h (by simp [e]))
    congr! 2; simp only [indicator]; split_ifs <;> simp
  rw [← T.resp_avg M, ← this, Finset.mul_sum]; gcongr with i
  linarith [(T.avg_rise M (M' i) t z).2, pow_le_pow_left₀ (T.total_nonneg (fun _ => d2_nonneg ..) z) (b i) 2]

theorem mean_unit_le (M : Marked m) (p : 0 < η) (norm : ∀ t, ∫ z in unitBand Z ξ, |‖T.avg m t z‖ ^ 2 - a| ≤ η ^ 2)
    (height : ∀ t, ∫ z in unitBand Z ξ, (T.avg m t z).height.toReal / exp (Z.pos z - t) ≤ η ^ 2) (t) (k : ℕ) :
    ∫ z in unitBand Z ξ, d2 (T.avg m (t - k * log 2) z) (T.avg m t z) ≤ k * (3 * η) := by
  induction k with
  | zero => simp
  | succ k ih =>
  rw [Nat.cast_succ, add_one_mul, ← sub_sub]; generalize t - k * log 2 = u at *
  have := T.bddReal_height_avg M (u - log 2)
  have H := height (u - log 2)
  have sq (z) := T.d2_avg_unit_sq M z (sub_le_self u (log_nonneg one_le_two))
  obtain ⟨f, e⟩ : ∃ f : Z → ℝ, ∀ z, (T.avg m (u - log 2) z).height.toReal / exp (Z.pos z - (u - log 2)) = f z := ⟨_, fun _ => rfl⟩
  simp only [e, sub_sub_cancel, exp_log two_pos] at this H sq
  have := mean_mono (μ := volume.restrict (unitBand Z ξ)) (f := fun z => 2 * η * d2 (T.avg m (u - log 2) z) (T.avg m t z))
    (g := fun z => 2 * η * d2 (T.avg m u z) (T.avg m t z) + |‖T.avg m u z‖ ^ 2 - a| + |‖T.avg m (u - log 2) z‖ ^ 2 - a| + 2 * f z + η ^ 2) <| .of_forall fun z => by
      grw [d2_triangle _ (T.avg m u z)]
      linarith [sq z, sq_nonneg (d2 (T.avg m (u - log 2) z) (T.avg m u z) - η), le_abs_self (‖T.avg m u z‖ ^ 2 - a), neg_abs_le (‖T.avg m (u - log 2) z‖ ^ 2 - a)]
  linear at this; grw [ih, norm, norm, H] at this; nlinarith

omit [Averaging L] in
theorem mean_rampDist_le {Y Y' : Z → L.SubspaceFlag} (y : BddFlags Y) (y' : BddFlags Y') (d : ∀ ξ' ≥ ξ, ∫ z in unitBand Z ξ', d2 (Y' z) (Y z) ≤ η) {h h' t t' : ℝ}
    (h0 : 0 < h) (l : h * exp (-t) ≤ h' * exp (-t')) (p k) :
    ∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick h (Z.pos z - t) (p, v)) (Y z) (Y (z * T.θ (p, v) ^ (k : ℕ))) ∂placesOver D p ≤
      (∫ z in unitBand Z ξ, ∫ v, rampDist v (D.thick h' (Z.pos z - t') (p, v)) (Y' z) (Y' (z * T.θ (p, v) ^ k)) ∂placesOver D p) + 2 * η := by
  have := Integers.log_prime_pos p
  refine (mean_mono (g := fun z => ∫ v, d2 (Y' z) (Y z) + (rampDist v (D.thick h' (Z.pos z - t') (p, v)) (Y' z) (Y' (z * T.θ (p, v) ^ k)) +
    d2 (Y' (z * T.θ (p, v) ^ k)) (Y (z * T.θ (p, v) ^ k))) ∂placesOver D p) (.of_forall fun z => mean_mono ((ae_ord_pos D p).mono fun v o => ?_))).trans ?_
  · refine (rampDist_mono v _ _ (b := D.thick h' (Z.pos z - t') (p, v)) (thick_pos o h0 _) ?_).trans ((rampDist_triangle _ _ _ (Y' z) _).trans (add_le_add
      (d2_comm (Y z) _ ▸ rampDist_le_l2Dist ..) ((rampDist_triangle ..).trans (add_le_add le_rfl (rampDist_le_l2Dist ..)))))
    simp only [PrimeDivisors.thick, sub_eq_add_neg, exp_add]
    linarith [mul_le_mul_of_nonneg_left l (show 0 ≤ log p * exp (Z.pos z) * D.ord p v by positivity)]
  have : ∫ z in unitBand Z ξ, ∫ v, d2 (Y' (z * T.θ (p, v) ^ k)) (Y (z * T.θ (p, v) ^ k)) ∂placesOver D p ≤ η := by
    rw [mean_swap (by fun_prop)]; simp only [mean_translate fun z => d2 (Y' z) (Y z), Z.pos_pow, T.pos_θ]
    simpa using d _ (by simp; positivity)
  linear; linarith [d ξ le_rfl]

end GaussianFoundations.SlidingFunctions.Box
