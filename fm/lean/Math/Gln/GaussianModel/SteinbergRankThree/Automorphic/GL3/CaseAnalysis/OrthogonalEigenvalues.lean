import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.DirichletDensity
import Gln.GaussianModel.SteinbergRankThree.Automorphic.GL3.CaseAnalysis.ScalarCubes

namespace SteinbergRankThree.Full.Cases

open Automorphic ComplexConjugate Filter Finset

variable {G : Type} [Group G] [TopologicalSpace G] (frob : ℕ → G) (a : ℕ → ℂ) (η : G → ℂ)

def IsDense : Prop := ∀ f : G → ℂ, Virtual f → (∀ g, 0 ≤ (f g).re) → Density (fun p => (f (frob p)).re) 0 → ∀ g, (f g).re = 0

def Small (x : ℕ → ℂ) : Prop := ∀ ε > 0, ∀ᶠ p in large, η (frob p) = 1 → ‖x p‖ ≤ ε * (1 + ‖a p‖)

structure Solves (ω Φ : G → ℂ) (n : ℕ) : Prop where
  char : IsChar 1 η
  cube (g) : η g ^ 3 = 1
  central : IsChar 1 ω
  cover : IsChar n Φ
  pos : 0 < n
  roots : ∀ ε > 0, ∀ᶠ p in large, η (frob p) = 1 → ∃ (κ : Type) (s : Finset κ) (z : κ → ℂ), #s = n ∧ (∀ j > 0, Φ (frob p ^ j) = ∑ i ∈ s, z i ^ (j : ℕ)) ∧
    ∀ i ∈ s, ‖z i‖ = 1 ∧ ‖z i ^ 3 - a p * z i ^ 2 + conj (a p) * ω (frob p) * z i - ω (frob p)‖ ≤ ε * (1 + ‖a p‖)

theorem eq_of_re {z : ℂ} {r : ℝ} (l : ‖z‖ ≤ r) (e : z.re = r) : z = r :=
  Complex.ext e (Complex.abs_re_eq_norm.1 (z.abs_re_le_norm.antisymm (l.trans (e ▸ le_abs_self _))))

theorem cubic_cases {z : ℂ} (h : z ^ 3 = 1) : z = 1 ∧ 1 + z + z ^ 2 = (3 : ℝ) ∨ 1 + z + z ^ 2 = 0 := by push_cast; grind

variable {frob a η} in
theorem Solves.untwist {θ ω Φ : G → ℂ} {n} (c : IsChar 1 θ) (h : Solves frob (fun p => θ (frob p) * a p) η ω Φ n) :
    Solves frob a η (fun g => star θ g ^ 3 * ω g) (star θ * Φ) n := by
  refine ⟨h.char, h.cube, (isChar_pow c.star 3).mul h.central, one_mul n ▸ c.star.mul h.cover, h.pos, fun ε o => (h.roots ε o).mono fun p r m => ?_⟩
  obtain ⟨κ, s, z, card, sum, r⟩ := r m
  have u := c.norm_eq (frob p)
  refine ⟨κ, s, (star θ (frob p) * z ·), card, fun j o => by simp only [Pi.mul_apply, c.star.map_pow, sum j o, mul_sum, mul_pow],
    fun i m => ⟨by simp [u, (r i m).1], le_of_eq_of_le ?_ ((r i m).2.trans_eq (by simp [u]))⟩⟩
  have ne : θ (frob p) ≠ 0 := norm_ne_zero_iff.1 (by simp [u])
  rw [← one_mul ‖_‖, ← (isChar_pow c 3).norm_eq (frob p), ← norm_mul]
  simp only [Pi.star_apply, RCLike.star_def, map_mul, ← Complex.inv_eq_conj u]
  congr 1; field_simp

variable {frob a η} {ω Φ : G → ℂ} {n : ℕ} (h : Solves frob a η ω Φ n)
include h

theorem Solves.cubes (dense : IsDense frob) (square : Density (‖a ·‖ ^ 2) 1)
    (orth : ∀ f : G → ℂ, Virtual f → Density (fun p => (a p * conj (f (frob p))).re) 0) (g) (m : η g = 1) : Φ (g ^ 3) = n * ω g := by
  have e : Virtual fun g => 1 + η g + η g ^ 2 := .char ((isChar_one.add h.char).add (isChar_pow h.char 2))
  have le (g) : ‖conj (ω g) * Φ (g ^ 3)‖ ≤ n := by simpa [h.central.norm_eq] using h.cover.norm_le _
  have w := (Virtual.char h.central).star
  have zero := dense _ (e.mul ((Virtual.const n).sub (w.mul (virtual_cube h.cover)))) (fun g => ?_) ?_ g
  · have := eq_of_re (le g) (by norm_num [m] at zero ⊢; linarith)
    linear_combination (norm := (push_cast; ring)) ω g * this - Φ (g ^ 3) * mul_conj_eq (h.central.norm_eq g)
  · obtain ⟨-, e⟩ | e := cubic_cases (h.cube g)
    · rw [e, Complex.re_ofReal_mul]; exact mul_nonneg three_pos.le (sub_nonneg.2 ((Complex.re_le_norm _).trans (le g)))
    · simp [e]
  refine (orth _ (e.mul ((Virtual.char h.cover).star.sub (w.mul (virtual_square h.cover)))).star).near
    (((Density.const 1).add square).smul (6 * n)) fun ε o => (h.roots ε o).mono fun p r => ?_
  obtain ⟨m, e⟩ | e := cubic_cases (h.cube (frob p))
  swap; · simp only [e, zero_mul, map_zero, mul_zero, sub_self, abs_zero]; positivity
  obtain ⟨κ, s, z, rfl, sum, r⟩ := r m
  have b := (Complex.abs_re_le_norm _).trans <| norm_mul_le_of_le (h.central.star.norm_eq (frob p)).le <| norm_sum_le_of_le s fun i m => (r i m).2
  have one := sum 1 one_pos
  simp only [pow_one] at one
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum 2 two_pos, ← sum 3 three_pos, ← one, sum_const, nsmul_eq_mul] at b
  rw [mul_sub, mul_add, show star ω (frob p) * (conj (a p) * ω (frob p) * Φ (frob p)) = conj (a p) * Φ (frob p) by
    linear_combination (norm := (simp; ring)) conj (a p) * Φ (frob p) * mul_conj_eq (h.central.norm_eq (frob p)),
    show star ω (frob p) * (#s * ω (frob p)) = #s by linear_combination (norm := (simp; ring)) #s * mul_conj_eq (h.central.norm_eq (frob p)),
    ← abs_neg] at b
  rw [e, Complex.conj_conj, mul_left_comm (a p), Complex.re_ofReal_mul, Complex.re_ofReal_mul, ← mul_sub, abs_mul, abs_of_pos three_pos]
  refine (mul_le_mul_of_nonneg_left (le_of_eq_of_le (congrArg _ (by simp; ring)) b) three_pos.le).trans ?_
  linarith [show 0 ≤ #s * ε * ((‖a p‖ - 1 / 4) ^ 2 + 7 / 16) by positivity]

theorem Solves.cases [IsTopologicalGroup G] (cubes : ∀ g, η g = 1 → Φ (g ^ 3) = n * ω g) : ∃ χ, IsChar 1 χ ∧
    ((∃ g, η g = 1 ∧ χ g ≠ 1) ∧ Small frob a η (fun p => χ (frob p) * a p - a p) ∨ Small frob a η fun p => χ (frob p) ^ 2 * a p - conj (a p)) := by
  have linear : ∀ ε > 0, ∀ᶠ p in large, η (frob p) = 1 → ∃ (κ : Type) (s : Finset κ) (z : κ → ℂ), #s = n ∧ Φ (frob p) = ∑ i ∈ s, z i ∧
      ∀ i ∈ s, ‖z i‖ = 1 ∧ z i ^ 3 = ω (frob p) ∧ ‖a p * z i - conj (a p) * ω (frob p)‖ ≤ ε * (1 + ‖a p‖) := fun ε o => by
    filter_upwards [h.roots ε o] with p r m
    obtain ⟨κ, s, z, rfl, sum, r⟩ := r m
    have w := mul_conj_eq (h.central.norm_eq (frob p))
    have le (i) (m : i ∈ s) : ‖conj (ω (frob p)) * z i ^ 3‖ ≤ 1 := by simp [h.central.norm_eq, (r i m).1]
    have all := (sum_eq_sum_iff_of_le fun i m => (Complex.re_le_norm _).trans (le i m)).1 <| by
      rw [← Complex.re_sum, ← mul_sum, ← sum 3 three_pos, cubes _ m, mul_comm, mul_assoc, w]; simp
    refine ⟨κ, s, z, rfl, by simpa using sum 1, fun i m => ?_⟩
    have e : z i ^ 3 = ω (frob p) := by linear_combination (norm := (push_cast; ring)) ω (frob p) * eq_of_re (le i m) (all i m) - z i ^ 3 * w
    refine ⟨(r i m).1, e, le_of_eq_of_le ?_ (r i m).2⟩
    rw [← one_mul ‖_‖, ← (r i m).1, ← norm_mul, ← norm_neg, e]; congr 1; ring
  have ne : (n : ℂ) ≠ 0 := mod_cast h.pos.ne'
  by_cases! scalar : ∀ g, η g = 1 → ‖Φ g‖ = n
  · obtain ⟨τ, c, e⟩ := exists_extension h.char h.cube h.cover h.pos scalar
    refine ⟨_, c.star, .inr fun ε o => (linear ε o).mono fun p r m => ?_⟩
    obtain ⟨κ, s, z, rfl, sum, r⟩ := r m
    have w := cubes _ m
    rw [e _ (by rw [h.char.map_pow, h.cube]), c.map_pow, mul_right_inj' ne] at w
    have b := norm_sum_le_of_le s fun i m => (r i m).2.2
    rw [sum_sub_distrib, ← mul_sum, ← sum, e _ m, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm, ← mul_sub, norm_mul,
      Complex.norm_natCast, mul_le_mul_iff_right₀ (mod_cast h.pos), ← w] at b
    refine le_of_eq_of_le ?_ b
    rw [← one_mul ‖_‖, ← (isChar_pow c 3).norm_eq (frob p), ← norm_mul]
    have := mul_conj_eq (c.norm_eq (frob p))
    congr 1; simp only [Pi.star_apply, RCLike.star_def]; clear * - this; grind
  obtain ⟨y, m, out⟩ := scalar
  obtain ⟨χ, c, one, non⟩ := exists_cubic h.char h.cube h.cover (fun g m => by simp [cubes g m, h.central.norm_eq]) m out
  refine ⟨χ, c, .inl ⟨non, fun ε o => (linear (ε / 4) (by positivity)).mono fun p r m => ?_⟩⟩
  obtain ⟨κ, s, z, rfl, sum, r⟩ := r m
  obtain ⟨i, m⟩ := card_pos.1 h.pos
  obtain ⟨u, e, l⟩ := r i m
  by_cases! same : ∀ j ∈ s, z j = z i
  · simp only [one (frob p) (by simp [sum, sum_congr rfl same, u]), one_mul, sub_self, norm_zero]; positivity
  obtain ⟨j, m, ne⟩ := same
  obtain ⟨u', e', l'⟩ := r j m
  have far : ‖z i - z j‖ ^ 2 = 3 := by rw [← norm_pow, show (z i - z j) ^ 2 = -3 * z i * z j by clear * - e e' ne; grind]; simp [u, u']
  have b := norm_sub_le_of_le l l'
  rw [sub_sub_sub_cancel_right, ← mul_sub, norm_mul] at b
  have := le_mul_of_one_le_right (norm_nonneg (a p)) (show 1 ≤ ‖z i - z j‖ by nlinarith [norm_nonneg (z i - z j)])
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, c.norm_eq]; linarith

end SteinbergRankThree.Full.Cases
