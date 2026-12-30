import Gln.GaussianModel.RationalPoints.Construction.Fourier.Main

noncomputable section
namespace GaussianFoundations.Points.Construction.Transport
open Filter Topology Construction.Fourier Poincare
variable {κ n : ℕ} {v : GaussianInt}

def chernFormSideParams (κ n : ℝ) (v : ℂ) (x : Fin 3 → ℝ) : Params := ⟨0, 0, 0, 0, 0, κ ^ 2 * n ^ 2, (κ ^ 2 - 1) * n ^ 2 + x 0, n ^ 2 + x 1, (n ^ 2 : ℝ) * v + x 2⟩

theorem exists_between (l : ‖(v : ℂ)‖ + 2 ≤ κ) : ∃ ε > 0, ∀ n > (0 : ℝ), ∀ x, ‖x‖ ≤ ε * n ^ 2 → Between (chernFormSideParams κ n v x) (κ ^ 2 / n ^ 2) := by
  have big : Complex.normSq v + 4 ≤ κ ^ 2 := by rw [← Complex.sq_norm]; nlinarith [norm_nonneg (v : ℂ)]
  have := Complex.normSq_nonneg v
  have key {f g : Params → ℝ} (h : f (chernFormSideParams κ 1 v 0) < g (chernFormSideParams κ 1 v 0)) (a : Continuous fun x => f (chernFormSideParams κ 1 v x)) (b : Continuous fun x => g (chernFormSideParams κ 1 v x)) :=
    a.continuousAt.eventually_lt b.continuousAt h
  have : ∀ᶠ x in 𝓝 0, Between (chernFormSideParams κ 1 v x) (κ ^ 2) := by
    refine ((key (f := 0) (g := (·.q₁)) ?_ ?_ ?_).and <| (key (f := (·.q₁)) (g := (·.ℓ)) ?_ ?_ ?_).and <|
      (key (f := fun t => Complex.normSq t.v) (g := fun t => t.q₁ * t.q₂) ?_ ?_ ?_).and <|
      (key (f := fun t => Complex.normSq t.v) (g := fun t => (t.ℓ - t.q₁) * (t.ℓ - t.q₂)) ?_ ?_ ?_).and <|
      (key (f := fun t => t.q₁ + t.q₂) (g := fun t => κ ^ 2 * (t.q₁ * t.q₂ - Complex.normSq t.v)) ?_ ?_ ?_).and <|
      key (f := fun t => t.ℓ - t.q₁ + (t.ℓ - t.q₂)) (g := fun t => κ ^ 2 * ((t.ℓ - t.q₁) * (t.ℓ - t.q₂) - Complex.normSq t.v)) ?_ ?_ ?_).mono
      fun _ ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e.le, f.le⟩
    all_goals first
      | (simp only [chernFormSideParams, Pi.zero_apply]; fun_prop)
      | (simp only [chernFormSideParams, Pi.zero_apply, one_pow, mul_one, add_zero, Complex.ofReal_one, Complex.ofReal_zero, one_mul]; nlinarith)
  obtain ⟨ε, pos, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 this
  refine ⟨ε, pos, fun n p x l => ?_⟩
  obtain ⟨x, rfl⟩ : ∃ y, n ^ 2 • y = x := ⟨(n ^ 2)⁻¹ • x, smul_inv_smul₀ (by positivity) _⟩
  have u := pow_pos p 2
  obtain ⟨a, b, c, d, e, f⟩ := @h x (by simpa [norm_smul, mul_comm ε, u] using l)
  have norm : Complex.normSq (chernFormSideParams κ n v (n ^ 2 • x)).v = (n ^ 2) ^ 2 * Complex.normSq (chernFormSideParams κ 1 v x).v := by simp [chernFormSideParams, ← mul_add, sq]
  generalize Complex.normSq (chernFormSideParams κ 1 v x).v = z at *
  constructor <;> (try rw [norm]) <;> simp only [chernFormSideParams, Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, le_div_iff₀ u] at a b c d e f ⊢
  · linear_combination n ^ 2 * a
  · linear_combination n ^ 2 * b
  · linear_combination n ^ 4 * c
  · linear_combination n ^ 4 * d
  · linear_combination n ^ 4 * e
  · linear_combination n ^ 4 * f

def hermitian (a b : ℤ) (z : GaussianInt) : Herm (Fin 2) := ⟨![![a, z], ![star z, b]], by simp⟩

def entryOf : Fin 2 → Fin 2 → Fin 3 := ![![0, 2], ![2, 1]]

variable (k : Type) [Field k] [Ground k] [CharZero k]

variable {k} in
theorem finrank_P₂ {ξ : LineBundle (Fin 2 → M k)} {Q K p} [NeZero n] (h : ξ.HasMatrix Q) (pos : 0 < (Q 1 1).re) (lt : 2 * (Q 1 1).re < n ^ 2) :
    (Module.finrank k (P₂ ξ n K p) : ℝ) = n ^ 2 * (2 * (Q 1 1).re) := by
  let := Fintype.ofFinite (torsion k n)
  have each a u : (Module.finrank k (transform (column a ξ) n u) : ℝ) = 2 * (Q 1 1).re := by
    exact_mod_cast (finrank_transform (by simpa [deg_column h]) (by rwa [deg_column h]) u).trans (deg_column h a)
  rw [P₂, finrank_piSubmodule, Nat.cast_sum, Finset.sum_eq_card_nsmul fun _ _ => each .., Finset.card_univ, Fintype.card_eq_nat_card, card_torsion]; simp

variable (κ n v) in
structure IsRoundedMatrix (q : ℕ) (Q₀ : Herm (Fin 2)) (c δ ρ : ℝ) (x : Fin 3 → ℝ) where
  (r : Fin 3 → ℝ) (Q : Herm (Fin 2)) (m : ℕ) (K : ℕ+) (η : LineBundle (Fin 2 → M k))
  close : dist r x ≤ δ
  pos : 0 < m
  low (i) : m < (Q i i).re
  high (i) : 2 * ((Q i i).re + m) < (q * (κ * n) : ℕ) ^ 2
  matrix : η.HasMatrix (Q + m • 1)
  bundles (ℓ : ℕ) [NeZero ℓ] : ℓ = q * (κ * n) → Bundles (P₁ η ℓ K) (P₂ η ℓ K) (chernFormSideParams κ n v r) (κ * n * 2 * K) (1 / q ^ 4) c
  rank (ℓ : ℕ) [NeZero ℓ] (p) : ℓ = q * (κ * n) → 1 / q ^ 4 * Module.finrank k (P₂ η ℓ K p) = (chernFormSideParams κ n v r).ℓ * (chernFormSideParams κ n v r).q₂
  small : 4 * m * (κ * n : ℝ) ^ 2 ≤ δ * q ^ 2
  near (g a b) : dist g x < ρ → ‖2 * ((Q a b : ℂ) - Q₀ a b) - (g (entryOf a b) * q ^ 2 : ℝ)‖ ≤ m / 2

theorem exists_isRoundedMatrix {R c δ : ℝ} (two : 2 ≤ κ) (one : 0 < n) (pos : 0 < δ) (le : δ ≤ R) (half : R ≤ n ^ 2 / 4)
    (between : ∀ x, ‖x‖ ≤ 2 * R → Between (chernFormSideParams κ n v x) c) : ∃ (q : ℕ+) (Q₀ : Herm (Fin 2)), (∀ i, 2 * (Q₀ i i).re = q ^ 2 * (![(κ ^ 2 - 1 : ℝ), 1] i * n ^ 2)) ∧
      ∃ ρ > 0, ∀ x, ‖x‖ ≤ R → Nonempty (IsRoundedMatrix κ n v k q Q₀ c δ ρ x) := by
  have two' : (4 : ℝ) ≤ κ ^ 2 := mod_cast Nat.pow_le_pow_left two 2
  have one' : (1 : ℝ) ≤ n ^ 2 := mod_cast Nat.pow_pos one
  obtain ⟨a, large⟩ := (((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop).const_mul_atTop pos |>.eventually_ge_atTop (6 * (κ * n : ℝ) ^ 2)).exists
  replace large : 6 * (κ * n : ℝ) ^ 2 ≤ δ * a ^ 2 := large
  have large' : 24 ≤ δ * a ^ 2 := by nlinarith
  have ne : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; norm_num at large')
  have u : (0 : ℝ) < 2 * a ^ 2 := by positivity
  let B (z : Fin 3 → ℤ) := hermitian (2 * a ^ 2 * ((κ ^ 2 - 1) * n ^ 2) + z 0) (2 * a ^ 2 * n ^ 2 + z 1) (2 * a ^ 2 * n ^ 2 * v + z 2)
  let r (z : Fin 3 → ℤ) i : ℝ := (z i + ![6, 6, 0] i) / (2 * a ^ 2)
  let round (x : Fin 3 → ℝ) i := ⌊2 * a ^ 2 * x i⌋
  have floor x i : (round x i : ℝ) ≤ 2 * a ^ 2 * x i ∧ 2 * a ^ 2 * x i < round x i + 1 := ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have close x : dist (r (round x)) x ≤ δ := (dist_pi_le_iff pos.le).2 fun i => by
    have : ![(6 : ℝ), 6, 0] i ∈ Set.Icc 0 6 := by fin_cases i <;> simp
    simp only [r, Real.dist_eq, abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ u, div_le_iff₀ u]
    constructor <;> linarith [floor x i, this.1, this.2]
  have bound {x : Fin 3 → ℝ} (l : ‖x‖ ≤ R) i := abs_le.1 ((norm_le_pi_norm x i).trans l)
  have finite : (round '' {x | ‖x‖ ≤ R}).Finite := (Set.finite_Icc (round fun _ => -R) (round fun _ => R)).subset <| Set.image_subset_iff.2 fun x l =>
    ⟨fun i => Int.floor_mono (mul_le_mul_of_nonneg_left (bound l i).1 u.le), fun i => Int.floor_mono (by grw [(bound l i).2])⟩
  have scaled z : Scaled (chernFormSideParams κ n v (r z)) (4 * a ^ 2) (2 * a * (κ * n)) (B z + 6 • 1) := by
    have : (a : ℂ) ≠ 0 := mod_cast ne.ne'
    refine ⟨by positivity, ?_, ?_, ?_, ?_⟩ <;> simp [chernFormSideParams, B, r, hermitian, sq, map_ofNat] <;> field_simp <;> ring
  obtain ⟨h, p, all⟩ := ((eventually_gt_atTop 0).and (finite.eventually_all.2 fun z m => eventually_bundles k (scaled z) <| between _ <| by
    obtain ⟨x, l, rfl⟩ := m; linarith [norm_le_norm_add_const_of_dist_le (close x), l.out])).exists
  obtain ⟨q, eq⟩ : ∃ q : ℕ+, (q : ℕ) = h * (2 * a) := ⟨⟨_, by positivity⟩, rfl⟩
  refine ⟨q, h ^ 2 • B 0, fun i => by fin_cases i <;> simp [eq, B, hermitian, sq] <;> ring, 1 / (4 * a ^ 2), by positivity, fun x l => ?_⟩
  have : NeZero (h * (2 * a) * (κ * n)) := ⟨by positivity⟩
  obtain ⟨K, p', bundles⟩ := all _ ⟨x, l, rfl⟩ (h * (2 * a) * (κ * n)) (by simp [parity_simps]) (mul_assoc ..)
  lift K to ℕ+ using p'
  have diag i : ∃ y : ℤ, (((h ^ 2 • B (round x)) i i).re = h ^ 2 * y) ∧ (6 : ℝ) < y ∧ 2 * (y + 6 : ℝ) < (2 * a * (κ * n)) ^ 2 := by
    have low i := mul_le_mul_of_nonneg_left (bound l i).1 u.le
    have high i := mul_le_mul_of_nonneg_left (bound l i).2 u.le
    have := mul_le_mul_of_nonneg_left half u.le
    have := mul_le_mul_of_nonneg_left le u.le
    have := mul_le_mul_of_nonneg_left two' (mul_nonneg u.le (sq_nonneg (n : ℝ)))
    fin_cases i
    · exact ⟨2 * a ^ 2 * ((κ ^ 2 - 1) * n ^ 2) + round x 0, by simp [B, hermitian, sq], by push_cast; constructor <;> linarith [floor x 0, low 0, high 0]⟩
    · exact ⟨2 * a ^ 2 * n ^ 2 + round x 1, by simp [B, hermitian, sq], by push_cast; constructor <;> linarith [floor x 1, low 1, high 1]⟩
  choose y re low high using diag
  refine ⟨r (round x), h ^ 2 • B (round x), h ^ 2 * 6, K, (Pic.L k (h ^ 2 • (B (round x) + 6 • 1))).out, close x, by positivity, fun i => ?_, fun i => ?_,
    .of_cls (by rw [Pic.cls_out, smul_add, mul_smul]), ?_, ?_, ?_, fun g i j d => ?_⟩
  · rw [re]; rify; linear_combination h ^ 2 * low i
  · rw [re, eq]; rify; linear_combination h ^ 2 * high i
  · rw [eq]; rintro _ _ rfl
    convert bundles K dvd_rfl (κ * n * 2 * K) (by push_cast; ring) _ (Pic.cls_out _) using 1
    push_cast; ring
  · rintro _ _ _ rfl
    have e : ((h ^ 2 • (B (round x) + 6 • 1) : Herm (Fin 2)) 1 1).re = ((h ^ 2 • B (round x)) 1 1).re + h ^ 2 * 6 := by simp [sq]
    rw [finrank_P₂ (.of_cls (Pic.cls_out _)) (by rw [e, re]; rify; have := (by norm_num : (0 : ℝ) < 6).trans (low 1); positivity)
      (by rw [e, re, eq]; rify; linear_combination h ^ 2 * high 1), eq]
    simp [chernFormSideParams, B, r, hermitian, sq]; field_simp; ring
  · rw [eq]; push_cast; linear_combination 4 * h ^ 2 * large
  have d := (lt_div_iff₀' (by positivity)).1 ((dist_le_pi_dist g x (entryOf i j)).trans_lt d)
  rw [Real.dist_eq, ← abs_of_pos (show (0 : ℝ) < 4 * a ^ 2 by positivity), ← abs_mul, abs_lt] at d
  rw [show _ - _ = ((h ^ 2 * (2 * round x (entryOf i j) - 4 * a ^ 2 * g (entryOf i j)) : ℝ) : ℂ) by
    fin_cases i <;> fin_cases j <;> simp [eq, B, hermitian, entryOf] <;> ring, Complex.norm_real, norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
  grw [show ‖(_ : ℝ)‖ ≤ 3 from abs_le.2 (by constructor <;> linarith [floor x (entryOf i j)])]
  push_cast; linarith

end GaussianFoundations.Points.Construction.Transport
