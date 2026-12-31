import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cuts.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.GridBound
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.HilbertPolynomial
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pullback.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.Pushforward.Main
import Gln.GaussianModel.SteinbergRankThree.Picard.Slices.Cover.GradedRing.Main

namespace SteinbergRankThree.Picard.Slices
open GaussianFoundations Filter Finset Topology

variable {κ ι S : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι] [CommRing S] {δ : ℝ}

theorem Pencils.eventually_near_multiaffineInterpolant (R : Pencils ι S) {W : ι → ℕ} (l : 1 ≤ W) (p : 0 < δ) : ∀ᶠ η in 𝓝[>] 0, ∀ r,
    HasPair R.sec R.x R.ϖ W η r → ∀ a ≤ W, ‖multiaffineInterpolant (fun c => r (corner c)) (a ·) - r a‖ ≤ δ := by
  obtain ⟨C, -, k⟩ := exists_grid_bound (1 : ι → ℕ) ((Set.finite_Iic W).image fun a i => (a i : ℂ)).isCompact
  obtain ⟨ε, p, o⟩ := (eventually_mul_le (C + 1) p).exists
  filter_upwards [eventually_near_poly W R.x_mem p] with η u r h a m
  obtain ⟨q, d, u⟩ := u r h
  have e (a) (m : a ≤ W) : ‖r a - MvPolynomial.aeval (fun j => (a j : ℂ)) q‖ ≤ ε := by rw [aeval_natCast]; exact_mod_cast u a m
  refine (norm_sub_le_norm_sub_add_norm_sub ..).trans ((add_le_add (k _ (sub_mem (multiaffineInterpolant_mem_gridPolys (fun c => r (corner c)) (π := id)
    (by simp [filter_eq'])) (aeval_mem_gridPolys fun m o j => Nat.le_of_lt_succ (d m o j))) ε (fun b t => ?_) _ ⟨a, m, rfl⟩)
      ((norm_sub_rev ..).trans_le (e a m))).trans (by linarith))
  obtain ⟨c, rfl⟩ : ∃ c, corner c = b := ⟨univ.filter (b · = 1), funext fun i => by have : b i ≤ 1 := t i; grind [corner]⟩
  simpa [multiaffineInterpolant_at_corner] using e _ (t.trans l)

theorem Nets.Cover.exists_slices {N : Nets κ S} (X : N.Cover) {T : Finset ((κ → ℕ) × S)} (h : ∀ s ∈ T, s.2 ∈ N.sec s.1) (n : ℕ) :
    ∃ c c' d : κ → ℕ, ∀ᶠ D in atTop, ∀ b v W : κ → ℕ, Fits (b ∘ X.π) (v ∘ X.π) ((D + d) ∘ X.π) → 3 • b ≤ W → ∀ δ > 0, ∃ η > 0, ∀ r,
      HasPair N.sec N.x N.ϖ (W + c') η r → ∃ Q ∈ gridPolys N.n, (∀ a ≤ W, ‖Q (a ·) - r (c + a)‖ ≤ δ) ∧
        ∃ Y : List (Graded N.sec D), (∀ E ∈ Y, E.Regular N.x ∧ E.Kills 0 N.ϖ ∧ E.IsPrime T n) ∧
          ∃ u > 0, ∀ a ≤ D, |(Y.map (·.rank a)).sum / u - (Q fun j => b j + a j + v j * Complex.I).re| ≤ δ := by
  obtain ⟨S', _, R, ⟨φ⟩, ring⟩ := X.exists_pencils
  obtain ⟨T', h, d, push⟩ := φ.exists_push h n
  obtain ⟨D₀, cut⟩ := R.exists_slices h n
  obtain ⟨c, c', pull⟩ := X.exists_pull
  refine ⟨c, c', d, ?_⟩
  filter_upwards [eventually_ge_atTop d, eventually_all.2 fun i => eventually_ge_atTop fun _ : κ => D₀ i] with D l l₀ b v W fits w δ p
  obtain ⟨C, cut⟩ := cut _ _ ((D + d) ∘ X.π) (fun i => le_add_right (l₀ i (X.π i))) fits
  obtain ⟨K, o, pull⟩ := pull W
  obtain ⟨η, ⟨p, small⟩, near⟩ := ((eventually_mul_le C p).and (R.eventually_near_multiaffineInterpolant (W := W ∘ X.π)
    (fun i => (Nat.mul_pos three_pos (fits.pos i).2).trans_le (w _)) p)).exists
  refine ⟨η / K, by positivity, fun r h => ?_⟩
  obtain ⟨f, h, e⟩ := pull _ (by positivity) r h
  rw [mul_div_cancel₀ η o.ne'] at h
  replace h := ring _ η _ h
  refine ⟨_, multiaffineInterpolant_mem_gridPolys (fun c => f (corner c)) X.card_fibre, fun a m => by rw [← e a m]; exact near f h (a ∘ X.π) fun _ => m _, ?_⟩
  obtain ⟨E, A, B, m, reg, kills, -, u, hu, ra, rb, ranks⟩ := h.mono (W := 3 • b ∘ X.π) fun _ => w _
  obtain ⟨Y, good, t, ht, sum⟩ := cut E A B reg kills m _ (by positivity) ra rb
  obtain ⟨Z, good, same⟩ : ∃ Z : List (Graded N.sec D), (∀ E ∈ Z, E.Regular N.x ∧ E.Kills 0 N.ϖ ∧ E.IsPrime T n) ∧
      ∀ a, Z.map (·.rank a) = Y.map (·.rank (a ∘ X.π)) := by
    clear sum
    induction Y with
    | nil => exact ⟨[], by simp⟩
    | cons F Y h =>
      rw [List.forall_mem_cons] at good
      obtain ⟨Z, k, e⟩ := h good.2
      obtain ⟨G, g, f⟩ := push D l F good.1.1 good.1.2.1 good.1.2.2
      exact ⟨G :: Z, List.forall_mem_cons.2 ⟨g, k⟩, fun a => by simp only [List.map_cons, e, f]⟩
  refine ⟨Z, good, t * u, mul_pos ht hu, fun a m => ?_⟩
  have k : charge A (v ∘ X.π) (b ∘ X.π + a ∘ X.π) - charge B (v ∘ X.π) (b ∘ X.π + a ∘ X.π) =
      u * (multiaffineInterpolant (fun c => f (corner c)) ((fun j => b j + a j + v j * Complex.I) ∘ X.π)).re := by
    simp only [charge, ← Complex.sub_re, ← Complex.re_ofReal_mul, multiaffineInterpolant, ← sum_sub_distrib, mul_sum, ← mul_sub]
    congr! 2 with c
    rw [mul_left_comm, ← Complex.ofReal_mul, ← ranks _ fun i => ?_]
    · simp [Graded.rank]
    · have := (fits.pos i).2
      simp only [corner, Pi.smul_apply, smul_eq_mul]; split_ifs <;> omega
  refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) ((sum (a ∘ X.π) fun _ => le_add_right (m _)).trans (by nlinarith))) hu
  rw [k, ← abs_of_pos hu, ← abs_mul, abs_of_pos hu, mul_sub, ← div_div, mul_div_cancel₀ _ hu.ne', same]

end SteinbergRankThree.Picard.Slices
