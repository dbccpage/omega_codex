import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Taylor
import Gln.GaussianModel.SteinbergRankThree.PadicHalfSpace.Analytic.PropagationOfSmallness

noncomputable section
namespace SteinbergRankThree.Half
open scoped NNReal MatrixGroups Topology
open Function Set Filter

open MvPowerSeries (coeff)

variable [Datum] {P : Type} [Leaf P] {z : P} {R : ℕ} {r : ℝ≥0}

private theorem inv_pow_le {a b : ℕ} (h : a ≤ b) : (ℓ : ℝ≥0)⁻¹ ^ b ≤ (ℓ : ℝ≥0)⁻¹ ^ a := pow_le_pow_right_of_le_one' (inv_le_one_of_one_le₀ one_lt_ell.le) h
private theorem inv_pow_le_one (a : ℕ) : (ℓ : ℝ≥0)⁻¹ ^ a ≤ 1 := inv_pow_le a.zero_le
private theorem inv_pow_pos (a : ℕ) : 0 < (ℓ : ℝ≥0)⁻¹ ^ a := pow_pos (inv_pos.2 ell_pos) a

theorem inv_pow_mul_height_lt (h : z ∈ region P R) {j : ℕ} (l : R < j) : (ℓ : ℝ≥0)⁻¹ ^ j * height z < 1 :=
  mul_height_lt h (by rw [inv_pow, inv_mul_lt_one₀ (pow_pos ell_pos j)]; exact pow_lt_pow_right₀ one_lt_ell l)

theorem three_circles (h : z ∈ region P R) (p : 0 < r) : ∃ C : ℕ, ∀ (𝕜) (ε : ℝ≥0), ∀ f ∈ Integral 𝕜 (region P (R + 1)),
    (∀ y ∈ disc z r, ‖f y‖₊ ≤ ε ^ C) → ∀ y ∈ region P R, ‖f y‖₊ ≤ ε := (three_circles_uniform P R p).imp fun _ k => k.2 z h

theorem small_on_disc (h : z ∈ region P R) {𝕜 f} (a : f ∈ Integral 𝕜 (region P (R + 1))) {j n : ℕ}
    (k : ∀ α : Var P →₀ ℕ, α.degree < n → ‖coeff α (taylor z f)‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ ^ j) ^ n) :
    ∀ y ∈ disc z ((ℓ : ℝ≥0)⁻¹ ^ (R + 1 + j)), ‖f y‖₊ ≤ ((ℓ : ℝ≥0)⁻¹ ^ j) ^ n := by
  have s := inv_pow_mul_height_lt h R.lt_add_one
  simpa only [one_mul, ← pow_add] using a.1.schwarz (B := 1) (n := n) s (fun y m => a.2 y (region_mono R.le_succ (disc_subset_region h s m))) (inv_pow_le_one j)
    fun α l => by rw [one_mul, ← pow_add]; exact mul_le_of_le_of_le_one (k α l) (pow_le_one' (inv_pow_le_one _) _)

variable (P R) in
theorem small_of_taylor_uniform : ∃ C : ℕ, ∀ z ∈ region P R, ∀ (𝕜) (n : ℕ), ∀ f ∈ Integral 𝕜 (region P (R + 1)),
    (∀ α : Var P →₀ ℕ, α.degree < C * n → ‖coeff α (taylor z f)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (C * n)) → ∀ y ∈ region P R, ‖f y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ n := by
  refine (three_circles_uniform P R (inv_pow_pos (R + 1 + 1))).imp fun C H z h 𝕜 n f a k => H.2 z h 𝕜 _ f a ?_
  simpa only [pow_one, pow_mul'] using small_on_disc h a (j := 1) (n := C * n) (by simpa only [pow_one])

theorem small_of_taylor (h : z ∈ region P R) : ∃ C : ℕ, ∀ (𝕜) (n : ℕ), ∀ f ∈ Integral 𝕜 (region P (R + 1)),
    (∀ α : Var P →₀ ℕ, α.degree < C * n → ‖coeff α (taylor z f)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (C * n)) → ∀ y ∈ region P R, ‖f y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ n :=
  (small_of_taylor_uniform P R).imp fun _ k => k z h

variable (P R) in
theorem small_of_translates (p : 0 < r) : ∃ C : ℕ, ∀ z ∈ region P R, ∀ (𝕜) (n : ℕ), ∀ f ∈ Integral 𝕜 (region P (R + 1)),
    (∀ a : Var P → ℚ_[ℓ], ‖a‖₊ ≤ r → ∀ y ∈ region P R, (∀ i, coord y i - coord z i = algebraMap _ Cl (a i)) → ‖f y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (C * n)) →
      ∀ y ∈ region P R, ‖f y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ n := by
  obtain ⟨j, big, lt⟩ := ((eventually_gt_atTop R).and
    ((NNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (inv_lt_one_of_one_lt₀ one_lt_ell)).eventually_le_const p)).exists
  obtain ⟨d, card⟩ := exists_eq' (a' := Fintype.card (Var P))
  obtain ⟨C, -, H⟩ := three_circles_uniform P R (inv_pow_pos (j + (d + 1)))
  refine ⟨(d + 1) * C, fun z h 𝕜 n f a k => H z h 𝕜 _ f a ?_⟩
  have s := inv_pow_mul_height_lt h big
  have s' := inv_pow_mul_height_lt h (j := j + (d + 1)) (by omega)
  obtain ⟨t, e⟩ : ∃ t : ℚ_[ℓ], ‖algebraMap _ Cl t‖₊ = (ℓ : ℝ≥0)⁻¹ ^ (j + (d + 1)) := ⟨ℓ ^ _, by rw [map_pow, map_natCast, nnnorm_pow, nnnorm_ell]⟩
  have tail (α : Var P →₀ ℕ) (l : C * n ≤ α.degree) : ‖coeff α (taylor z f) * algebraMap _ Cl t ^ α.degree‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ ((d + 1) * C * n) := by
    rw [nnnorm_mul, nnnorm_pow, e, pow_add, mul_pow, ← mul_assoc, ← pow_mul _ (d + 1)]
    exact mul_le_of_le_one_of_le ((a.1.cauchy s).1 (fun y m => a.2 y (region_mono R.le_succ (disc_subset_region h s m))) α) (inv_pow_le (by rw [mul_assoc]; gcongr))
  refine (a.1.cauchy s').2 fun α => ?_
  rw [← e, ← nnnorm_pow, ← nnnorm_mul, ← pow_mul']
  obtain l | l := le_or_gt (C * n) α.degree
  · exact (tail α l).trans (inv_pow_le (by gcongr; nlinarith))
  refine (coeff_le_of_nodes Nat.cast_injective (IsUltrametricDist.nnnorm_natCast_le_one Cl) prod_nat_nodes (fun x => ?_) tail l).trans_eq ?_
  · have b (i) : ‖algebraMap _ Cl (t * x i)‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (j + (d + 1)) := by
      rw [map_mul, nnnorm_mul, map_natCast]; exact mul_le_of_le_of_le_one e.le (IsUltrametricDist.nnnorm_natCast_le_one ..)
    obtain ⟨y, m, u⟩ := exists_mem_disc s' b
    refine ⟨f y, ?_, k _ (pi_nnnorm_le_iff.2 fun i => (nnnorm_algebraMap' Cl _).ge.trans ((b i).trans ((inv_pow_le (by omega)).trans lt))) y (disc_subset_region h s' m) u⟩
    simpa only [u, map_mul, map_natCast, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum, mul_assoc] using a.1.hasSum_taylor s' m
  · rw [← card, ← pow_mul', mul_assoc, add_one_mul, pow_add, inv_pow, mul_inv_cancel_left₀ (pow_pos ell_pos _).ne']

variable (P R) in
theorem small_of_jets_uniform (p : 0 < r) (m : ℕ) : ∃ δ > (0 : ℝ≥0), ∀ z ∈ region P R, ∀ S : Set P,
    (∀ a : Var P → ℚ_[ℓ], ‖a‖₊ ≤ r → ∃ y ∈ S, ∀ i, ‖coord y i - coord z i - algebraMap _ Cl (a i)‖₊ ≤ δ) →
    ∀ (𝕜) (n : ℕ), ∀ f ∈ Integral 𝕜 (region P (R + 1)), (∀ y ∈ S, ∀ α : Var P →₀ ℕ, α.degree < n → ‖coeff α (taylor y f)‖₊ ≤ δ ^ n) →
      ∀ y ∈ region P R, ‖f y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (m * n) := by
  obtain ⟨C, H⟩ := small_of_translates P R p
  refine ⟨_, inv_pow_pos (R + 1 + C * m), fun z h S dense 𝕜 n f a k => H z h 𝕜 _ f a fun b l x i e => ?_⟩
  obtain ⟨y, s, d⟩ := dense b l
  have d : y ∈ disc x ((ℓ : ℝ≥0)⁻¹ ^ (R + 1 + C * m)) := fun j => by simpa only [← e, sub_sub_sub_cancel_right] using d j
  rw [← mul_assoc, pow_mul]
  exact small_on_disc (disc_subset_region i (inv_pow_mul_height_lt i (by omega)) d) a
    (fun α l => (k y s α l).trans (pow_le_pow_left' (inv_pow_le (by omega)) n)) x (disc_symm d)

theorem small_of_jets (h : z ∈ region P R) (p : 0 < r) (m : ℕ) : ∃ δ > (0 : ℝ≥0), ∀ S : Set P,
    (∀ a : Var P → ℚ_[ℓ], ‖a‖₊ ≤ r → ∃ y ∈ S, ∀ i, ‖coord y i - coord z i - algebraMap _ Cl (a i)‖₊ ≤ δ) →
    ∀ (𝕜) (n : ℕ), ∀ f ∈ Integral 𝕜 (region P (R + 1)), (∀ y ∈ S, ∀ α : Var P →₀ ℕ, α.degree < n → ‖coeff α (taylor y f)‖₊ ≤ δ ^ n) →
      ∀ y ∈ region P R, ‖f y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (m * n) := (small_of_jets_uniform P R p m).imp fun _ k => ⟨k.1, k.2 z h⟩

theorem exists_small_of_jets (h : z ∈ region P R) (m : ℕ) : ∃ δ > (0 : ℝ≥0), ∃ S : Finset P,
    (∀ y ∈ S, y ∈ region P R ∧ ∀ 𝕜 : Coef, 𝕜.Has z → 𝕜.Has y) ∧
    ∀ (𝕜) (n : ℕ), ∀ f ∈ Integral 𝕜 (region P (R + 1)), (∀ y ∈ S, ∀ α : Var P →₀ ℕ, α.degree < n → ‖coeff α (taylor y f)‖₊ ≤ δ ^ n) →
      ∀ y ∈ region P R, ‖f y‖₊ ≤ (ℓ : ℝ≥0)⁻¹ ^ (m * n) := by
  obtain ⟨r, p, s⟩ := exists_radius z
  obtain ⟨δ, p, H⟩ := small_of_jets h p m
  obtain ⟨A, sub, fin, cov⟩ := (isCompact_closedBall (0 : Var P → ℚ_[ℓ]) r).finite_cover_balls (e := δ) p
  choose y d e using fun a : A => exists_mem_disc s fun i =>
    (nnnorm_algebraMap' Cl (a.1 i)).trans_le ((nnnorm_le_pi_nnnorm _ i).trans (mem_closedBall_zero_iff.1 (sub a.2)))
  have := fin.to_subtype
  refine ⟨δ, p, (finite_range y).toFinset, ?_⟩
  simp only [Finite.mem_toFinset]
  refine ⟨forall_mem_range.2 fun a => ⟨disc_subset_region h s (d a), fun 𝕜 k i => eq_add_of_sub_eq (e a i) ▸ add_mem (by simp) (k i)⟩, H _ fun a l => ?_⟩
  obtain ⟨b, m, k⟩ := mem_iUnion₂.1 (cov (mem_closedBall_zero_iff.2 l))
  exact ⟨_, ⟨⟨b, m⟩, rfl⟩, fun i => by rw [e, ← map_sub, nnnorm_algebraMap']; exact (norm_le_pi_norm (b - a) i).trans (mem_ball_iff_norm'.1 k).le⟩

end SteinbergRankThree.Half
