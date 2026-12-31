import Gln.Reciprocity.AllWeights.EtaleCohomology.DelignePurity.Defs

noncomputable section

open Finset

namespace ReciprocityAllWeights.EtaleCohomologyOfVarieties

namespace SignedMultiset

theorem split {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (2 * d + 1), f i = ∑ i ∈ range d, f i + f d + ∑ k ∈ range d, f (d + 1 + k) := by
  rw [show 2 * d + 1 = (d + 1) + d by ring, Finset.sum_range_add, Finset.sum_range_succ]

theorem split' {M : Type*} [AddCommMonoid M] (d : ℕ) (f : ℕ → M) :
    ∑ i ∈ range (2 * (d + 1) + 1), f i =
      ∑ i ∈ range d, f i + f d + f (d + 1) + f (d + 2) + ∑ k ∈ range d, f (d + 1 + k + 2) := by
  rw [show 2 * (d + 1) + 1 = (d + 1 + 1 + 1) + d by ring, Finset.sum_range_add, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ]
  congr 1
  exact Finset.sum_congr rfl fun k _ => by congr 1; ring

theorem norm_sum_le {M : Multiset ℂ} {B : ℝ} (h : ∀ x ∈ M, ‖x‖ ≤ B) : ‖M.sum‖ ≤ M.card * B := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have h1 := h a (Multiset.mem_cons_self _ _)
    have h2 := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    have h3 := norm_add_le a M.sum
    rw [Multiset.sum_cons, Multiset.card_cons]
    push_cast
    linarith

theorem le_re_sum {M : Multiset ℂ} {B : ℝ} (h : ∀ x ∈ M, -B ≤ x.re) : -(M.card * B) ≤ M.sum.re := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    have h1 := h a (Multiset.mem_cons_self _ _)
    have h2 := ih fun x hx => h x (Multiset.mem_cons_of_mem hx)
    rw [Multiset.sum_cons, Multiset.card_cons, Complex.add_re]
    push_cast
    linarith

theorem re_le_re_sum {M : Multiset ℂ} (h : ∀ x ∈ M, 0 ≤ x.re) {a : ℂ} (ha : a ∈ M) : a.re ≤ M.sum.re := by
  obtain ⟨N, rfl⟩ := Multiset.exists_cons_of_mem ha
  have := le_re_sum (M := N) (B := 0) fun x hx => by simpa using h x (Multiset.mem_cons_of_mem hx)
  rw [Multiset.sum_cons, Complex.add_re]
  linarith

theorem norm_signed_le (n : ℕ) (e : ℕ → ℕ) (f : ℕ → ℂ) (c : ℕ → ℝ) (h : ∀ i < n, ‖f i‖ ≤ c i) :
    ‖∑ i ∈ range n, (-1 : ℂ) ^ e i * f i‖ ≤ ∑ i ∈ range n, c i :=
  (_root_.norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => by simpa using h i (Finset.mem_range.1 hi))

end SignedMultiset

theorem norm_le_of_section {d : ℕ} {s C : ℝ} (hs : 1 < s) {G F : ℕ → Multiset ℂ} (G0 : ∀ i, 0 ∉ G i) (F0 : ∀ i, 0 ∉ F i)
    (low : ∀ i < d, G i = F i) (middle : G d ≤ F d)
    (dualG : ∀ i j, i + j = 2 * (d + 1) → G j = (G i).map (((s : ℂ) ^ 2) ^ (d + 1) / ·))
    (dualF : ∀ i j, i + j = 2 * d → F j = (F i).map (((s : ℂ) ^ 2) ^ d / ·))
    (bound : ∀ i, ∀ β ∈ F i, ‖β‖ ≤ s ^ (i + 1))
    (parity : ∀ β ∈ F d, (∀ i ≤ 2 * d, i ≠ d → β ∉ F i) → ∃ j, j % 2 = d % 2 ∧ ‖β‖ = s ^ j)
    (real : ∀ i, ∀ γ ∈ G i, ‖γ‖ ≤ 2 * γ.re)
    (near : ‖alternating (d + 1) G 1 - (s : ℂ) ^ 2 * alternating d F 1‖ ≤ C * s ^ (d + 2)) :
    (∀ i ≤ 2 * (d + 1), i ≠ d + 1 → ∀ γ ∈ G i, ‖γ‖ ≤ s ^ (i + 1)) ∧ ∀ γ ∈ G (d + 1),
      ‖γ‖ ≤ 2 * (C + 3 * (∑ i ∈ range (2 * (d + 1) + 1), ((G i).card : ℝ)) + ‖alternating d F 0‖) * s ^ (d + 2) := by
  have s0 : 0 < s := by linarith
  have mono : ∀ {a b : ℕ}, a ≤ b → s ^ a ≤ s ^ b := fun h => pow_le_pow_right₀ hs.le h
  have nQ : ‖(s : ℂ) ^ 2‖ = s ^ 2 := by rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg s0.le]
  have rQ : ∀ z : ℂ, ((s : ℂ) ^ 2 * z).re = s ^ 2 * z.re := fun z => by
    rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  generalize (s : ℂ) ^ 2 = Q at *
  have key : ∀ M : Multiset ℂ, M.map (Q ^ (d + 1) / ·) = (M.map (Q ^ d / ·)).map (Q * ·) := fun M => by
    rw [Multiset.map_map]
    exact Multiset.map_congr rfl fun x _ => by simp only [Function.comp]; ring
  have high : ∀ k < d, G (d + 1 + k + 2) = (F (d + 1 + k)).map (Q * ·) := fun k hk => by
    rw [dualG (d - 1 - k) _ (by omega), dualF (d - 1 - k) (d + 1 + k) (by omega), low _ (by omega), key]
  have mid : G (d + 2) ≤ (F d).map (Q * ·) := by
    rw [dualG d _ (by omega), key]
    refine Multiset.map_le_map ?_
    exact (Multiset.map_le_map middle).trans (dualF d d (by omega)).symm.le
  have pos : ∀ i, ∀ γ ∈ G i, 0 ≤ γ.re := fun i γ h => by
    have := real i γ h
    have := norm_nonneg γ
    linarith
  have scale : ∀ i, ∀ γ ∈ (F i).map (Q * ·), ‖γ‖ ≤ s ^ (i + 2 + 1) := fun i γ h => by
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 h
    rw [norm_mul, nQ, show s ^ (i + 2 + 1) = s ^ 2 * s ^ (i + 1) by ring]
    exact mul_le_mul_of_nonneg_left (bound i β hβ) (by positivity)
  have first : ∀ i ≤ 2 * (d + 1), i ≠ d + 1 → ∀ γ ∈ G i, ‖γ‖ ≤ s ^ (i + 1) := fun i hi hne γ hγ => by
    rcases lt_trichotomy i d with h | rfl | h
    · exact bound i γ (low i h ▸ hγ)
    · exact bound _ γ (Multiset.mem_of_le middle hγ)
    · by_cases h2 : i = d + 2
      · subst h2
        exact scale d γ (Multiset.mem_of_le mid hγ)
      · obtain ⟨k, rfl⟩ : ∃ k, i = d + 1 + k + 2 := ⟨i - d - 3, by omega⟩
        exact scale _ γ (high k (by omega) ▸ hγ)
  refine ⟨first, fun γ hγ => ?_⟩
  obtain ⟨Z, hZ⟩ := Multiset.le_iff_exists_add.1 mid
  have T0 : 0 < s ^ (d + 2) := by positivity
  have reZ : ∀ z ∈ Z, -s ^ (d + 2) ≤ z.re := fun z hz => by
    have hz' : z ∈ (F d).map (Q * ·) := hZ ▸ Multiset.mem_add.2 (Or.inr hz)
    obtain ⟨β, hβ, rfl⟩ := Multiset.mem_map.1 hz'
    by_cases h : ∀ i ≤ 2 * d, i ≠ d → β ∉ F i
    · obtain ⟨j, hj, hn⟩ := parity β hβ h
      have h1 : j ≤ d + 1 := (pow_le_pow_iff_right₀ hs).1 (hn ▸ bound d β hβ)
      have h2 : ‖Q * β‖ ≤ s ^ (d + 2) := by
        rw [norm_mul, nQ, hn, ← pow_add]
        exact mono (by omega)
      have := (abs_le.1 (Complex.abs_re_le_norm (Q * β))).1
      linarith
    · push Not at h
      obtain ⟨i, hi, hne, hm⟩ := h
      suffices 0 ≤ (Q * β).re by linarith
      rcases lt_or_gt_of_ne hne with h | h
      · rw [rQ]
        exact mul_nonneg (by positivity) (pos i β (low i h ▸ hm))
      · obtain ⟨k, rfl⟩ : ∃ k, i = d + 1 + k := ⟨i - d - 1, by omega⟩
        exact pos _ _ (high k (by omega) ▸ Multiset.mem_map_of_mem _ hm)
  have sumZ := SignedMultiset.le_re_sum reZ
  have cardZ : (Z.card : ℝ) ≤ (F d).card := by
    have := congrArg Multiset.card hZ
    rw [Multiset.card_map, Multiset.card_add] at this
    exact_mod_cast (by omega : Z.card ≤ (F d).card)
  rw [SignedMultiset.split' d fun i => ((G i).card : ℝ)]
  have a0 : 0 ≤ ∑ i ∈ range d, ((G i).card : ℝ) := by positivity
  have e0 : 0 ≤ ∑ k ∈ range d, ((G (d + 1 + k + 2)).card : ℝ) := by positivity
  have cardF : ((F d).card : ℝ) ≤ ‖alternating d F 0‖ + ∑ i ∈ range d, ((G i).card : ℝ) +
      ∑ k ∈ range d, ((G (d + 1 + k + 2)).card : ℝ) := by
    have h1 := SignedMultiset.norm_signed_le d (fun i => i) (fun i => ((F i).map (· ^ 0)).sum) (fun i => ((G i).card : ℝ))
      fun i hi => by simp [low i hi]
    have h2 := SignedMultiset.norm_signed_le d (fun k => d + 1 + k) (fun k => ((F (d + 1 + k)).map (· ^ 0)).sum)
      (fun k => ((G (d + 1 + k + 2)).card : ℝ)) fun k hk => by simp [high k hk]
    have h3 : ‖(-1 : ℂ) ^ d * ((F d).map (· ^ 0)).sum‖ = (F d).card := by simp
    have h4 : ∀ x y z : ℂ, ‖y‖ ≤ ‖x + y + z‖ + ‖x‖ + ‖z‖ := fun x y z => by
      have e : y = x + y + z - x - z := by ring
      calc ‖y‖ = ‖x + y + z - x - z‖ := congrArg _ e
        _ ≤ ‖x + y + z - x‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ _ := by have := norm_sub_le (x + y + z) x; linarith
    rw [← h3, alternating, SignedMultiset.split]
    exact (h4 _ _ _).trans (add_le_add (add_le_add le_rfl h1) h2)
  have nL : ‖∑ i ∈ range d, (-1 : ℂ) ^ i * (G i).sum‖ ≤ (∑ i ∈ range d, ((G i).card : ℝ)) * s ^ d := by
    rw [Finset.sum_mul]
    exact SignedMultiset.norm_signed_le d (fun i => i) (fun i => (G i).sum) _ fun i hi =>
      SignedMultiset.norm_sum_le fun x hx => (first i (by omega) (by omega) x hx).trans (mono (by omega))
  have nD : ‖(G d).sum‖ ≤ (G d).card * s ^ (d + 2) :=
    SignedMultiset.norm_sum_le fun x hx => (first d (by omega) (by omega) x hx).trans (mono (by omega))
  have ident : (G (d + 1)).sum + Z.sum = (G d).sum - (-1) ^ d * (alternating (d + 1) G 1 - Q * alternating d F 1
      - ∑ i ∈ range d, (-1 : ℂ) ^ i * (G i).sum + Q * ∑ i ∈ range d, (-1 : ℂ) ^ i * (G i).sum) := by
    have h1 : ∑ i ∈ range d, (-1 : ℂ) ^ i * (F i).sum = ∑ i ∈ range d, (-1 : ℂ) ^ i * (G i).sum :=
      Finset.sum_congr rfl fun i hi => by rw [low i (Finset.mem_range.1 hi)]
    have h2 : ∑ k ∈ range d, (-1 : ℂ) ^ (d + 1 + k + 2) * (G (d + 1 + k + 2)).sum =
        Q * ∑ k ∈ range d, (-1 : ℂ) ^ (d + 1 + k) * (F (d + 1 + k)).sum := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [high k (Finset.mem_range.1 hk), Multiset.sum_map_mul_left, Multiset.map_id', pow_add _ _ 2]
      ring
    have h3 : Q * (F d).sum = (G (d + 2)).sum + Z.sum := by
      rw [← Multiset.sum_add, ← hZ, Multiset.sum_map_mul_left, Multiset.map_id']
    have h4 : ((-1 : ℂ) ^ d) * (-1) ^ d = 1 := by rw [← mul_pow]; simp
    simp only [alternating, pow_one, Multiset.map_id']
    rw [SignedMultiset.split', SignedMultiset.split, h1, h2, pow_add _ d 1, pow_add _ d 2]
    generalize (-1 : ℂ) ^ d = ε at h4 ⊢
    linear_combination ((G d).sum - (G (d + 1)).sum + (G (d + 2)).sum - Q * (F d).sum) * h4 - h3
  have nQL : ‖Q * ∑ i ∈ range d, (-1 : ℂ) ^ i * (G i).sum‖ ≤ (∑ i ∈ range d, ((G i).card : ℝ)) * s ^ (d + 2) := by
    rw [norm_mul, nQ]
    refine (mul_le_mul_of_nonneg_left nL (by positivity)).trans (le_of_eq ?_)
    ring
  have nL' := nL.trans (mul_le_mul_of_nonneg_left (mono (by omega : d ≤ d + 2)) a0)
  have tri : ∀ x m l q : ℂ, ‖x - (-1) ^ d * (m - l + q)‖ ≤ ‖x‖ + ‖m‖ + ‖l‖ + ‖q‖ := fun x m l q => by
    have h1 := norm_sub_le x ((-1) ^ d * (m - l + q))
    have h2 : ‖(-1 : ℂ) ^ d * (m - l + q)‖ = ‖m - l + q‖ := by simp
    have h3 := norm_add_le (m - l) q
    have h4 := norm_sub_le m l
    linarith
  have h1 := (Complex.re_le_norm ((G (d + 1)).sum + Z.sum)).trans (ident ▸ tri _ _ _ _)
  rw [Complex.add_re] at h1
  have h2 := SignedMultiset.re_le_re_sum (pos (d + 1)) hγ
  have h3 := real _ γ hγ
  have h4 := mul_le_mul_of_nonneg_right (cardZ.trans cardF) T0.le
  have p1 : 0 ≤ ((G d).card : ℝ) * s ^ (d + 2) := by positivity
  have p2 : 0 ≤ ((G (d + 1)).card : ℝ) * s ^ (d + 2) := by positivity
  have p3 : 0 ≤ ((G (d + 2)).card : ℝ) * s ^ (d + 2) := by positivity
  have p4 := mul_nonneg e0 T0.le
  linarith

end ReciprocityAllWeights.EtaleCohomologyOfVarieties
