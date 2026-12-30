import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.Gap.LowerBound
import Gln.GaussianModel.RationalPoints.Construction.GradedFibre.OrbitCentres

noncomputable section
namespace GaussianFoundations.Points.Construction.Recording
open Finset GaussianFoundations.Flag MeasureTheory ProbabilityTheory

namespace Fibre
variable {L : Lin} [World L] {C η : ℝ} {n : ℕ} {ι Λ : Type} [Finite ι] [Fintype Λ] [DecidableEq Λ] {h : HardFlag L C n} (D : Fibre h ι Λ)
  (f : Equiv.Perm (Fin h.R) → ℝ)

theorem sum_size : ∑ ρ, (D.summands ρ).size f = Nat.card ι * (parts Unit h.partition).size f := by
  simp only [Summands.size]; rw [sum_comm]; simp [← sum_mul, sum_weight, mul_sum, mul_assoc]

theorem label_isFree (ρ t) : D.Free ((D.summands ρ).label f t).1 := by
  obtain ⟨X, x, e⟩ := D.free_sup (({π | t ≤ f π} : Finset _) ∩ ρ.fits) fun π _ => D.on_word π ρ.left
  obtain ⟨Y, y, e'⟩ := D.free_sup ρ.fits fun π _ => D.on_rest π ρ.left
  rw [Summands.label_apply, val_sup_summands, Layout.lower, e, e']
  exact ⟨_, fun π => (On _).sup (x π) (y π), (h.partition.mix_sup (fun π => D.apart (x π)) fun π => D.apart (y π)).symm⟩

theorem sum_gap_le {F G : ∀ ρ, Flag (D.Member ρ)} (pos : 0 < η) (d : ∑ ρ, d2 (F ρ) (G ρ) ^ 2 ≤ Nat.card ι * η) (u : ℝ) :
    u * ∑ ρ, (D.summands ρ).gap (F ρ) f ≤ u * ∑ ρ, (D.summands ρ).gap (G ρ) f + Nat.card ι * (u ^ 2 + η * (parts Unit h.partition).size f) := by
  have l (ρ) (_ : ρ ∈ univ) : η * u * ((D.summands ρ).gap (F ρ) f - (D.summands ρ).gap (G ρ) f) ≤
      u ^ 2 * d2 (F ρ) (G ρ) ^ 2 + η ^ 2 * (D.summands ρ).size f := by
    have := (D.summands ρ).size_nonneg f
    refine le_of_sq_le_sq ?_ (by positivity)
    linarith [mul_le_mul_of_nonneg_left ((D.summands ρ).gap_sub_sq (F ρ) (G ρ) f) (sq_nonneg (η * u)),
      sq_nonneg (u ^ 2 * d2 (F ρ) (G ρ) ^ 2 - η ^ 2 * (D.summands ρ).size f)]
  have l := sum_le_sum l
  simp only [sum_add_distrib, ← mul_sum, sum_sub_distrib, sum_size] at l
  exact le_of_mul_le_mul_left (by linarith [mul_le_mul_of_nonneg_left d (sq_nonneg u)]) pos

variable {D} in
theorem Recorded.gap_le (r : D.Recorded η) {u : ℝ} (pos : 0 ≤ u) : Nat.card ι * (u * (parts Unit h.partition).gap h.F f) ≤
    u * ∑ ρ, (D.summands ρ).gap (D.F₁ ρ) f + Nat.card ι * (u ^ 2 + η ^ 2 * (parts Unit h.partition).size f) := by
  have l (f) := r (fun ρ => (D.summands ρ).label f) f (D.label_isFree f) fun π => by
    simp only [Summands.meanOn_label, rk_summands, ← mul_sum, sum_weight]; ring
  have l := mul_le_mul_of_nonneg_left (add_le_add (l f) (l (-f))) pos
  simp only [← Summands.size_eq, sum_size, Summands.size_neg, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg _), Real.sqrt_mul_self (Nat.cast_nonneg _)] at l
  simp only [Summands.gap, sum_sub_distrib, sum_neg_distrib]
  rw [← Real.sq_sqrt ((parts Unit h.partition).size_nonneg f)]
  linarith [mul_nonneg (Nat.card ι).cast_nonneg (sq_nonneg (u - η * √((parts Unit h.partition).size f)))]

theorem sum_norm_F₁ : ∑ ρ, ‖D.F₁ ρ‖ ^ 2 ≤ Nat.card ι := by
  rw [← D.sum_rk_member]
  refine sum_le_sum fun ρ _ => ?_
  have := integral_mono_ae (D.F₁ ρ).integrable_sq (integrable_const 1) (Filter.Eventually.mono ((h.levels.map _).map _) fun x m => pow_le_one₀ m.1 m.2)
  simpa [Flag.norm_sq, D.rk_eq] using this

theorem splits_member [Halves L] {I : Type} [Fintype I] (g : Equiv.Perm (Fin h.R) → I → ZMod 2) {ρ} {X : D.Member ρ}
    (fix : ∀ i, D.signs ρ (g · i) X = X) : (D.summands ρ).Splits g X := by
  have (s : Finset (Equiv.Perm (Fin h.R))) : D.upper ρ ⊓ s.sup (parts ι h.partition) ≤ (s.sup (D.summands ρ)).1 := by
    rw [val_sup_summands, show s.sup (parts ι h.partition) = s.sup fun π => ⊤ ⊓ D.H π from sup_congr rfl (by simp [D.H_eq]), Layout.upper]
    simp only [sup_eq_mix, ← Maass.Partition.mix_inf]
    exact le_sup_of_le_left (h.partition.mix_mono fun π => by by_cases π ∈ s <;> by_cases π ∈ ρ.fits <;> simp [*])
  have split := splits_of_signs h.partition g (X := X.1) fun i => congrArg Between.val (fix i)
  refine Between.le_def.2 (split.trans (Finset.sup_le fun π k => le_trans ?_ (Between.le_def.1 (le_sup k))))
  exact le_inf inf_le_left ((inf_le_inf_right _ X.le).trans (this _))

theorem exists_split_near [Halves L] {F : ∀ ρ, Flag (D.Member ρ)} {M : ℝ} (m : ∀ a b, ∑ ρ, (D.signs ρ).moves (bits a b) (F ρ) ^ 2 ≤ M) {k : ℕ}
    (a : Fin k → Fin h.R → ZMod 2) : ∃ G : ∀ ρ, Flag (D.Member ρ), ∑ ρ, d2 (G ρ) (F ρ) ^ 2 ≤ k * M ∧
      ∀ ρ u, (D.summands ρ).Splits (fun π (p : Fin k × Fin h.R) => a p.1 (π.symm p.2)) (G ρ u) := by
  obtain ⟨s, e⟩ : ∃ s : (Fin k → Fin h.R → ZMod 2) →+ _, ∀ b, s b = ∑ t, bits (a t) (b t) := ⟨.mk' (fun b => ∑ t, bits (a t) (b t)) (by simp [sum_add_distrib]), fun _ => rfl⟩
  choose G fix d using fun ρ => ((D.signs ρ).comp s).exists_centre (F ρ) fun b => funext fun t => bits_add_self (b t)
  refine ⟨G, ?_, fun ρ u => D.splits_member _ fun p => ?_⟩
  · have l (b) (_ : b ∈ univ) : ∑ ρ, (D.signs ρ).moves (s b) (F ρ) ^ 2 ≤ k * M := by
      have := sum_le_sum fun ρ (_ : ρ ∈ univ) => (D.signs ρ).moves_sum (F ρ) bits_add_self univ fun t => bits (a t) (b t)
      rw [← e, sum_comm] at this
      exact this.trans ((sum_le_sum fun t _ => m (a t) (b t)).trans (by simp))
    have := sum_le_sum fun ρ (_ : ρ ∈ univ) => d ρ
    rw [← mul_sum, sum_comm] at this; simp only [Action.moves_comp] at this
    exact le_of_mul_le_mul_left ((this.trans (sum_le_sum l)).trans_eq (by rw [sum_const, nsmul_eq_mul, card_univ])) (mod_cast Fintype.card_pos)
  · rw [show (fun π : Equiv.Perm (Fin h.R) => a p.1 (π.symm p.2)) = s (Pi.single p.1 (Pi.single p.2 1)) by
      rw [e, Fintype.sum_eq_single p.1 fun t n => by simp [n]]
      ext π; simp [Pi.single_apply, bits_apply, ← Equiv.eq_symm_apply]]
    exact DFunLike.congr_fun (fix ρ _) u

theorem integral_gap_le [Halves L] {F : ∀ ρ, Flag (D.Member ρ)} {M x : ℝ} (m : ∀ a b, ∑ ρ, (D.signs ρ).moves (bits a b) (F ρ) ^ 2 ≤ M) {k : ℕ}
    (q : ℝ → Fin k → ZMod 2) (v : _ → ℝ) (l : MemLp (fun x => v (q x)) 2 (gaussianReal 0 1)) (me : Measurable fun x => v (q x)) (pos : 0 ≤ x)
    {W : ∀ ρ, ℕ → D.Member ρ} {N : Record Λ h.R → ℕ} (w : ∀ ρ, Chain (fun _ => True) (W ρ) (N ρ) ∧ Set.range (F ρ) ⊆ Set.range (W ρ)) :
    2 * x * ∫ ξ, ∑ ρ, (D.summands ρ).gap (F ρ) (rounded (fun x => v (q x)) univ ξ) ∂gauss _ ≤ x ^ 2 * (k * M) +
      ∑ ρ, ∫ ξ, (D.summands ρ).mismatch (W ρ) (N ρ) (rounded (fun x => v (q x)) univ ξ) (-rounded (fun x => v (q x)) univ ξ) ∂gauss _ := by
  have i (ρ) (_ : ρ ∈ univ) := (D.summands ρ).integrable_mismatch l (w ρ).1 me univ
  rw [← integral_const_mul]
  refine (integral_mono ((integrable_finsetSum _ fun ρ _ => (D.summands ρ).integrable_gap l me _ _).const_mul _)
    ((integrable_const (x ^ 2 * (k * M))).add (integrable_finsetSum _ i)) fun ξ => ?_).trans ?_
  · obtain ⟨G, d, s⟩ := D.exists_split_near m fun t i => q (ξ (false, i)) t
    have z (ρ) : (D.summands ρ).gap (G ρ) (rounded (fun x => v (q x)) univ ξ) = 0 := by
      refine .trans (congrArg _ ?_) ((D.summands ρ).gap_eq_zero _ (s ρ) fun c => (∑ j, v (fun t => c (t, j)) * ξ (true, j)) / √h.R)
      ext π; rw [Function.comp_apply, ← Equiv.sum_comp π]; simp [rounded]
    have := sum_le_sum fun ρ (_ : ρ ∈ univ) => (D.summands ρ).gap_le_mismatch _ _ _ (w ρ).1 (w ρ).2 (z ρ) pos
    simp only [sum_add_distrib, ← mul_sum] at this
    exact this.trans (add_le_add_left (mul_le_mul_of_nonneg_left d (sq_nonneg x)) _)
  · rw [integral_add' (integrable_const _) (integrable_finsetSum _ i), integral_finsetSum _ i]; simp

end Fibre

theorem forgets {C : ℝ} (c : 0 < C) : ∃ η > 0, ∃ β₀ > (0 : ℝ), ∀ {n : ℕ} {L : Lin} [World L] [Halves L] {h : HardFlag L C n}
    {ι Λ : Type} [Finite ι] [Fintype Λ] [DecidableEq Λ] (D : Fibre h ι Λ) (F : ∀ ρ, Flag (D.Member ρ)), 0 < n → D.Recorded η →
      ∑ ρ, d2 (F ρ) (D.F₁ ρ) ^ 2 ≤ Nat.card ι * η →
      (∀ a b, ∑ ρ, (D.signs ρ).moves (bits a b) (F ρ) ^ 2 ≤ Nat.card ι * (9 * C ^ 2 / n)) →
      ∀ (W : ∀ ρ, ℕ → D.Member ρ) (N : Record Λ h.R → ℕ), (∀ ρ, Chain (fun _ => True) (W ρ) (N ρ) ∧ Set.range (F ρ) ⊆ Set.range (W ρ)) →
      ∀ good : Record Λ h.R → Finset (Fin h.R), ∑ ρ, rk (⊤ : D.Member ρ) * (#(good ρ)ᶜ / h.R) ≤ Nat.card ι * η →
        Nat.card ι * β₀ ≤ ∑ ρ, ∫ ξ, D.mismatch ρ (W ρ) (N ρ) (reading (good ρ) ξ) (-reading univ ξ) ∂.pi fun _ => gaussianReal 0 1 := by
  obtain ⟨θ, t, e⟩ : ∃ θ > 0, C⁻¹ = 8 * θ := ⟨C⁻¹ / 8, by positivity, by ring⟩
  obtain ⟨k, k0, q, v, l, me, err⟩ := exists_rounding (δ := min (θ ^ 4) (min (θ ^ 2 / 6) 1)) (by positivity)
  set η := min (θ ^ 4) (min (θ ^ 2 / 6) 1) / k
  have η0 : 0 < η := by positivity
  have η₁ : η ≤ θ ^ 4 / k := div_le_div_of_nonneg_right (min_le_left ..) k.cast_nonneg
  obtain ⟨η₂, η₃⟩ : η ≤ θ ^ 2 / 6 ∧ η ≤ 1 := le_min_iff.1 ((div_le_self (by positivity) (mod_cast k0)).trans (min_le_right ..))
  refine ⟨η, η0, θ ^ 4 / k / 3, by positivity, ?_⟩
  intro n L _ _ h ι Λ _ _ _ D F pos r d m W N w good bad
  clear_value η
  obtain z | ι0 := ((Nat.card ι).cast_nonneg (α := ℝ)).eq_or_lt
  · rw [← z, zero_mul]; exact sum_nonneg fun ρ _ => integral_nonneg fun ξ => (D.summands ρ).mismatch_nonneg ..
  have norm : ∑ ρ, d2 (F ρ) 0 ^ 2 ≤ Nat.card ι * 4 := by
    have := sum_le_sum fun ρ (_ : ρ ∈ univ) => (pow_le_pow_left₀ (by simp) (d2_triangle (F ρ) (D.F₁ ρ) 0) 2).trans add_sq_le
    simp only [← mul_sum, sum_add_distrib, d2_zero] at this ⊢
    linarith [D.sum_norm_F₁, mul_le_mul_of_nonneg_left η₃ ι0.le]
  have three := gap_large h (η := η) (Γ := fun f => (∑ ρ, (D.summands ρ).gap (F ρ) f) / Nat.card ι) pos t e l
    ((integrable_finsetSum _ fun ρ _ => (D.summands ρ).integrable_gap l me _ _).div_const _) (by simp)
    (fun f g => by rw [← add_div, ← sum_add_distrib]; gcongr; exact Summands.gap_add_le ..)
    (fun f u => by rw [← mul_div_assoc, div_le_iff₀' ι0]; simpa using D.sum_gap_le f four_pos norm u)
    fun f u p => by
      rw [← sub_le_iff_le_add, ← mul_div_assoc, le_div_iff₀' ι0]
      linarith [r.gap_le f p, D.sum_gap_le f η0 d (-u),
        mul_le_mul_of_nonneg_left η₃ (mul_nonneg (mul_pos ι0 η0).le ((parts Unit h.partition).size_nonneg f))]
  replace three := le_trans (show 4 * θ ^ 2 ≤ _ by linarith only [err, η₂]) three
  rw [integral_div, ← mul_div_assoc, le_div_iff₀' ι0] at three
  have four := D.integral_gap_le (x := 4 * θ ^ 3 / k * √n) m q v l me (by positivity) w
  rw [show (4 * θ ^ 3 / k * √n) ^ 2 * (k * (Nat.card ι * (9 * C ^ 2 / n))) = 9 / 4 * Nat.card ι * (θ ^ 4 / k) by
    rw [mul_pow, Real.sq_sqrt n.cast_nonneg, inv_eq_iff_eq_inv.1 e]; field_simp; norm_num] at four
  have cost := sum_le_sum fun ρ (_ : ρ ∈ univ) => (D.summands ρ).integral_mismatch_le l (w ρ).1 me (pos.trans_le h.le) (good ρ)
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, show ∑ ρ, rk (⊤ : D.Member ρ) = _ from (sum_congr rfl fun _ _ => D.rk_eq ⊤).trans D.sum_rk_member] at cost
  change _ ≤ ∑ ρ, ∫ ξ, (D.summands ρ).mismatch (W ρ) (N ρ) (reading (good ρ) ξ) (-reading univ ξ) ∂gauss _
  linear_combination (cost + four + 8 * θ ^ 2 / k * three + 9 * Nat.card ι * err + 6 * bad + 15 * Nat.card ι * η₁ +
    55 / 4 * Nat.card ι * η0.le.trans η₁) / 3

end GaussianFoundations.Points.Construction.Recording
