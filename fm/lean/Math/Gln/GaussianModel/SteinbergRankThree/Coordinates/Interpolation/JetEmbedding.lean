import Gln.GaussianModel.SteinbergRankThree.Coordinates.Interpolation.PolynomialSequences
import Mathlib.Analysis.Complex.ExponentialBounds

noncomputable section

namespace SteinbergRankThree.Coordinates
open Filter Topology Maass Maass.Adic Real

variable [Datum] {F : Type} [NontriviallyNormedField F] [NormedAlgebra ℚ_[ℓ] F] [IsUltrametricDist F] {σ : Scale} {z : Fin 3 → F} {B r w η : ℝ}

structure IsNet (m : ℕ) (r : ℝ) (S : Set (Matrix (Fin 3) (Fin 3) ℚ_[ℓ])) : Prop where
  mem : ∀ a ∈ S, a ∈ matricesWithRowsInSubgroup m
  near : ∀ a ∈ matricesWithRowsInSubgroup m, ∃ b ∈ S, ∀ j, ‖a j - b j‖ ≤ r

theorem HasBoundedDistortion.size_le_jets (h : HasBoundedDistortion z B) {m : ℕ} {S} (N : IsNet m r S) {f : Pol F} {d n t : ℝ} (p : 0 ≤ d) (b : f ∈ below F d)
    (l : 6 * slack B * log (d + 2) + 81 * (B ^ 2 * r) ^ 3 * (d / ℓ ^ (3 * m)) < n)
    (J : ∀ a ∈ S, ∀ e : Fin 3 →₀ ℕ, e.degree < n → ‖(shifted (Coordinates.site z a) f).coeff e‖ ≤ t) : size z m 0 f ≤ exp (B * r * n) * t := by
  obtain ⟨a₀, m₀, l₀⟩ := N.near 0 (zero_mem _)
  have pr : 0 ≤ r := (norm_nonneg _).trans (l₀ 0)
  have pB := h.pos
  have pl : 0 ≤ log (d + 2) := log_nonneg (by linarith)
  have pt : 0 ≤ t := (norm_nonneg _).trans (J a₀ m₀ 0 (lt_of_le_of_lt (by rw [map_zero, Nat.cast_zero]; positivity) l))
  have q : 0 ≤ B * r := by positivity
  have s := size_nonneg (z := z) (m := m) (ρ := 0) (f := f)
  refine le_of_le_max_mul (exp_lt_one_iff.2 (sub_neg.2 l)) (by positivity) (size_le_iff_gauss.2 fun a c => ?_)
  obtain ⟨a', c', near⟩ := N.near a c
  have : shifted (Coordinates.site z a) f = shifted (Coordinates.site z (a - a')) (shifted (Coordinates.site z a') f) := by simp [shifted_shifted]
  refine (gauss_mono (ρ' := fun _ => B * r) le_rfl (fun _ => q) _).trans ?_
  rw [this, gauss_shifted (v := Coordinates.site z (a - a')) (ρ := fun _ => B * r) fun j => (h _).1.trans (by gcongr; exact near j), gauss_le_iff fun _ => q]
  intro e
  rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum]
  obtain k | k := lt_or_ge (e.degree : ℝ) n
  · refine le_max_of_le_right ?_
    grw [J a' c' e k, mul_comm t, ← k, mul_comm (B * r), exp_nat_mul, ← add_one_le_exp]
    gcongr ?_ ^ _ * _; linarith
  refine le_max_of_le_left ?_
  have q' : 0 ≤ B * r * 3 := by positivity
  have three : exp n ≤ 3 ^ e.degree := by grw [k, ← exp_one_pow, exp_one_lt_three]
  grw [exp_sub, div_mul_eq_mul_div, le_div_iff₀ (exp_pos _), three, mul_assoc, ← mul_pow,
    (size_const_le_iff q').1 (h.size_le b fun _ => q') a' (N.mem _ c') e, Fin.sum_const, h.potential_le q', exp_add]
  gcongr ?_ * exp ?_ * _
  · exact (exp_log (by positivity)).ge.trans (by rw [log_pow]; push_cast; rfl)
  · exact le_of_eq (by ring)

variable {m : σ → ℕ}

variable (F) in
theorem eventually_size_le_jets (P : σ.Poly fun i => ℓ ^ m i) (l : 81 * (B ^ 2 * r) ^ 3 * w < η) (R : ℝ) : ∃ C, ∀ᶠ i in σ.𝒰,
    ∀ z ζ : Fin 3 → F, HasBoundedDistortion z B → ‖ζ‖ ≤ R → ∀ S, IsNet (m i) r S → ∀ f ∈ below F (w * unitDeg m i), ∀ t ≥ 0,
    (∀ a ∈ S, ∀ e : Fin 3 →₀ ℕ, e.degree < η * σ.N i → ‖(shifted (site z a + ζ) f).coeff e‖ ≤ t) → size z (m i) 1 f ≤ exp (C * σ.N i) * t := by
  obtain ⟨δ, e⟩ := exists_gt (3 * w * (B * max 1 R) ^ 3)
  use δ + B * r * η
  filter_upwards [eventually_size_le F P (by positivity) e, eventually_slack_le P w (6 * slack B) (half_pos (sub_pos.2 l))]
    with i grow small z ζ h n S N f b t p J
  obtain q | q := le_total (w * unitDeg m i) 0
  · rw [below_nonpos b q, size_zero]; positivity
  have pN : (0 : ℝ) < σ.N i := Nat.cast_pos.2 (σ.N_pos i)
  have b' := shifted_mem_below b ζ
  have := h.size_le_jets N q b' (n := η * σ.N i) (t := t) ?_ (by simpa only [shifted_shifted] using J)
  · grw [size_mono (ρ' := fun _ => max 1 R) zero_le_one fun _ => le_max_left ..,
      ← size_shifted (v := ζ) fun j => (norm_le_pi_norm _ j).trans (le_max_of_le_right n), grow z h _ b', this, ← mul_assoc, ← exp_add]
    exact le_of_eq (by ring_nf)
  · rw [← log_le_iff_le_exp (by positivity), log_pow] at small
    rw [unitDeg_div]; push_cast at small; nlinarith

theorem HasBoundedDistortion.faint_of_jets (h : HasBoundedDistortion z B) (P : σ.Poly fun i => ℓ ^ m i) (l : 81 * (B ^ 2 * r) ^ 3 * w < η) {f : σ → Pol F}
    (d : OfDegree m w f) {S : σ → Set _} (N : ∀ᶠ i in σ.𝒰, IsNet (m i) r (S i)) {ζ} (J : ∀ C, ∀ᶠ i in σ.𝒰, ∀ a ∈ S i, ∀ e : Fin 3 →₀ ℕ,
      e.degree < η * σ.N i → ‖(shifted (Coordinates.site z a + ζ) (f i)).coeff e‖ ≤ exp (C * σ.N i)) : Faint z m f := by
  obtain ⟨C', e⟩ := eventually_size_le_jets F P l ‖ζ‖
  refine Coordinates.faint_iff.2 fun C => ?_
  filter_upwards [e, d, N, J (C - C')] with i e d N J
  grw [e z ζ h le_rfl _ N _ d _ (exp_nonneg _) J, ← exp_add, ← add_mul, add_sub_cancel]

theorem HasBoundedDistortion.faint_of_vanishes (h : HasBoundedDistortion z B) (P : σ.Poly fun i => ℓ ^ m i) (l : 81 * (B ^ 2 * r) ^ 3 * w < η) {f : σ → Pol F}
    (d : OfDegree m w f) (s : ∀ᶠ i in σ.𝒰, r ≤ ℓ ^ m i) {ζ A}
    (N : ∀ b : Matrix (Fin 3) (Fin 3) ℚ_[ℓ], ∃ a : D, η ≤ A (addr a) ∧ ∀ j, ‖b j - matL a j‖ ≤ r) (V : Vanishes z m ζ A f) : Faint z m f := by
  refine h.faint_of_jets P l d (ζ := ζ) (S := fun i => {b | b ∈ matricesWithRowsInSubgroup (m i) ∧ ∃ a : D, η ≤ A (addr a) ∧ matL a = b}) ?_ fun C => ?_
  · filter_upwards [s] with i s
    refine ⟨fun _ c => c.1, fun b c => ?_⟩
    obtain ⟨a, t, n⟩ := N b
    exact ⟨_, ⟨fun j => by simpa using sub_mem (c j) (mem_rowBall_iff_norm_le.2 ((n j).trans s)), a, t, rfl⟩, n⟩
  · filter_upwards [vanishes_iff.1 V C] with i V
    rintro _ ⟨c, a, t, rfl⟩ e n
    exact V a c e (by grw [← t]; exact n)

end SteinbergRankThree.Coordinates
