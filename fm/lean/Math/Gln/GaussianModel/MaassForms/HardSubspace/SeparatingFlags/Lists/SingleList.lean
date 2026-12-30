import Gln.GaussianModel.MaassForms.HardSubspace.Scales.BlockSwaps
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Defs
import Gln.GaussianModel.MaassForms.HardSubspace.SeparatingFlags.Lists.WordCount

noncomputable section
namespace Maass.HardSubspace₂.SeparatingFlags₂.Lists
open GaussianFoundations Scales Set Filter Letters Real
variable {L : Lin} [Ranked L] {ι κ P : Type} [Finite ι] [Finite κ] [Finite P] {a l m : ℝ} {y : SubspaceFlag₂ L ι} {g : Mat ι ι}

theorem lowers_smul (h : Lowers g y l) (p : 0 < a) (o : a * l ≤ m) : Lowers g (a • y) m := fun t v k => by
  rw [Flag.smul_apply _ p] at k ⊢; exact y.antitone (by field_simp; linarith) (h _ v k)

theorem disp_smul_of_nonneg (y : SubspaceFlag₂ L (P → Bool)) (p : 0 ≤ a) (S) : exchangeDisplacement (a • y) S = a * exchangeDisplacement y S := by
  simp only [exchangeDisplacement, ex, rootMeanSquare_gap, Flag.map_smul, Flag.d2_smul _ _ p, mul_div_assoc]

theorem weight_log {α : Type} (f : ℕ → α) : weight (range fun t => (f t, ⌈logb 2 (4 * (t + 1) ^ 2)⌉₊)) ≤ 2⁻¹ := by
  calc _ ≤ ∑' t : ℕ, ENNReal.ofReal (4 * (t + 1 : ℝ) ^ 2)⁻¹ := (weight_range _).trans <| ENNReal.tsum_le_tsum fun t => by
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.inv_pow, ENNReal.inv_le_inv]
        exact ENNReal.ofReal_le_of_le_toReal (by simpa using (logb_le_iff_le_rpow one_lt_two (by positivity)).1 (Nat.le_ceil _))
    _ ≤ _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) WordCount.hasSum_inv_four_mul_succ_sq.summable, WordCount.hasSum_inv_four_mul_succ_sq.tsum_eq]
      exact ENNReal.ofReal_le_of_le_toReal (by norm_num; nlinarith [pi_lt_d2, pi_pos])

theorem exists_one [H : HasFlags] : ∃ c > (0 : ℝ), ∀ᶠ J : ℕ in atTop, ∀ (K : Type) [Field K] [NumberField K] (g : ℕ → Mat (Bits (2 ^ J)) (Bits (2 ^ J))),
    ExistsAdmissibleModel K fun L _ => ∃ y : SubspaceFlag₂ L _, (∀ t, Neutral (y t)) ∧ Bounded y ∧ c * √2 ^ J ≤ exchangeDisplacement y univ ∧ ∀ t, Lowers (g t) y (log (2 * (t + 1))) := by
  obtain ⟨c, p, H⟩ := H.out
  refine ⟨6⁻¹ * √c, by positivity, (H 4).mono fun J H K _ _ g => ?_⟩
  obtain ⟨T, sub, span, mass⟩ := exists_spans (Z := 2) <| mass_le_two <| weight_log fun t => .of fun a b : _ × Unit => (g t).row a.1 b.1
  refine (H K _ T mass span).imp' fun L _ _ ⟨y, n, f⟩ => ⟨(6⁻¹ : ℝ) • y.map (fibre ()), fun t => ?_, (Bounded.map f.bounded _).smul (by simp), ?_,
    fun j => lowers_smul (l := ⌈logb 2 (4 * (j + 1) ^ 2)⌉₊) (fun t v m => mem_fibre.2 ?_) (by simp) ?_⟩
  · rw [Flag.smul_apply _ (by simp)]; exact Neutral.comap (n _)
  · have : (y.map (fibre ())).map (spread (.refl _)) = y := by ext; simp [mem_fibre]; exact ⟨(· ()), fun h _ => h⟩
    rw [disp_smul_of_nonneg _ (by simp), ← whole_eq, ← whole_spread (ρ := Unit), this, mul_assoc]; gcongr
    exact le_of_sq_le_sq (by rw [mul_pow, sq_root, sq_sqrt p.le, ← displacement_eq]; exact f.far) (measureRootMeanSquare_nonneg _)
  · simpa [Fintype.sum_prod_type, Mat.app, Finsupp.linearCombination_apply, Finsupp.sum_fintype] using f.obeys _ (sub ⟨j, rfl⟩) t _ (mem_fibre.1 m)
  · have a : 2⁻¹ ≤ log 2 := by linarith [log_two_gt_d9]
    have b : 2⁻¹ ≤ log (2 * (j + 1)) := a.trans (by gcongr; simp)
    have : 0 ≤ log (2 * (j + 1)) := by linarith
    grw [show (4 * (j + 1) ^ 2 : ℝ) = (2 * (j + 1)) ^ 2 by ring, logb, log_pow, Nat.ceil_lt_add_one (by positivity), ← a, div_inv_eq_mul]; push_cast; linarith

end Maass.HardSubspace₂.SeparatingFlags₂.Lists
