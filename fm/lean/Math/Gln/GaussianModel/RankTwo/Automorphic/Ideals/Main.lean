import Gln.GaussianModel.RankTwo.Automorphic.Ideals.MeanSquare

noncomputable section
namespace Automorphic
open Finset Filter Real
variable {F : Type} [Field F] [NumberField F] {g : Place F → ℝ} {C : ℝ}

theorem frequently_bounded (p : ∀ v, 0 ≤ g v) (h : ∀ s ∈ Set.Ioc (1 : ℝ) 2, ∀ P : Finset (Place F), ∑ v ∈ P, g v / (pnorm v : ℝ) ^ s ≤ C * (1 - log (s - 1))) :
    ∃ M, ∃ᶠ P in atTop, primeSum 1 P g ≤ M := by
  obtain ⟨D, z, l⟩ := ((eventually_gt_atTop 0).and (eventually_gt_atTop C)).exists
  refine ⟨D * exp 1, fun big => ?_⟩
  obtain ⟨N, big⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually big)
  obtain ⟨K, n, k⟩ := ((eventually_ge_atTop N).and (((tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul_atTop
    (sub_pos.2 l)).eventually_gt_atTop (C + D * log (N + 1)))).exists
  let u v := g v / (log (pnorm v) * exp (log (pnorm v) * (K + 1 : ℝ)⁻¹))
  have pos (v : Place F) := log_pos (x := pnorm v) (mod_cast one_lt_pnorm v)
  have low (i) (a : N ≤ i) (b : i ≤ K) : D * (log (i + 1) - log (N + 1)) ≤ primeSum i 0 u := by
    induction i, a using Nat.le_induction with
    | base => simpa using primeSum_nonneg fun v => div_nonneg (p v) (by positivity)
    | succ i a ih =>
      have w : primeSum 1 i g * ((i + 1) * exp 1)⁻¹ ≤ primeSum 1 i u := (primeSum_mul_const ..).ge.trans <| primeSum_le fun v m => by
        have a := (mem_primeWindow.1 m).2.2.le
        have := pos v; have := p v
        rw [← div_eq_mul_inv]; dsimp only [u]; gcongr
        exact mul_inv_le_one_of_le₀ (a.trans (mod_cast b.trans K.le_succ)) (by positivity)
      have s := log_le_sub_one_of_pos (x := (i + 1 + 1) / (i + 1)) (by positivity)
      rw [log_div (by positivity) (by positivity), sub_le_iff_le_add] at s
      grw [Nat.cast_succ, primeSum_split i.cast_nonneg zero_le_one, zero_add, ← ih (by omega), ← w, ← (not_le.1 (big i a)).le, s]
      exact le_of_eq (by field)
  have := (low K n le_rfl).trans <| le_of_eq_of_le (sum_congr rfl fun v _ => ?_)
    (h (1 + (K + 1 : ℝ)⁻¹) ⟨by simp; positivity, by linarith [inv_le_one_of_one_le₀ (a := (K + 1 : ℝ)) (by simp)]⟩ (primeWindow F K 0))
  · rw [add_sub_cancel_left, log_inv] at this; dsimp at k; linarith
  have q := pnorm_pos v; have := pos v
  rw [rpow_add q, rpow_one, rpow_def_of_pos q]; dsimp only [u, smul_eq_mul]; field_simp

theorem tight_eigenvalue [HasFourth] [Known.RankinSelberg] (f : Eigenform F) : Tight (f.α + f.β) := by
  have t := meanSquare_eigenvalue f 1 one_pos
  obtain ⟨M, k⟩ := frequently_bounded (g := (‖(f.α + f.β) ·‖ ^ 4)) (fun _ => by positivity) (HasFourth.primes f).choose_spec
  generalize f.α + f.β = b at t k
  obtain ⟨Λ, p, big⟩ := ((eventually_gt_atTop (0 : ℝ)).and (((tendsto_pow_atTop two_ne_zero).const_div_atTop M).eventually_le_const (u := 1 / 4) (by simp))).exists
  refine ⟨⟨2, t.eventually_le_const (by simp)⟩, Λ, 1 / 2, by norm_num, k.mp ((t.eventually_const_le (u := 3 / 4) (by norm_num)).mono fun P c d => ?_)⟩
  have : primeSum 1 P (‖b ·‖ ^ 2) ≤ primeSum 1 P fun v => (if ‖b v‖ ≤ Λ then ‖b v‖ ^ 2 else 0) + ‖b v‖ ^ 4 * (Λ ^ 2)⁻¹ := primeSum_mono fun v => by
    split_ifs with l
    · exact le_add_of_nonneg_right (by positivity)
    rw [zero_add, le_mul_inv_iff₀ (by positivity), pow_add _ 2 2]; gcongr; exact le_of_not_ge l
  grw [primeSum_add, primeSum_mul_const, d, ← div_eq_mul_inv] at this; linarith

end Automorphic
