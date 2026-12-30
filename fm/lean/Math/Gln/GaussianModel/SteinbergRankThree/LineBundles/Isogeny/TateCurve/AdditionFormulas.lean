import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.JacobiSeries
import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.TateCurve.JacobiQuarticGroupLaw
noncomputable section
namespace SteinbergRankThree.Isogeny.Jacobi
variable {K : Type*} [NormedField K] {q ρ v w : K}

def θ₁ (q w : K) : K := w * θ q (-q * w ^ 2)
def θ₂ (q w : K) : K := w * θ q (q * w ^ 2)
def θ₃ (q w : K) : K := θ q (1 * w ^ 2)
def θ₄ (q w : K) : K := θ q (-1 * w ^ 2)

def point (ρ w : K) : Pt K :=
  ⟨θ₄ (ρ ^ 4) w / θ₄ (ρ ^ 4) 1, ρ * θ₁ (ρ ^ 4) w / θ₄ (ρ ^ 4) 1, θ₂ (ρ ^ 4) w * θ₃ (ρ ^ 4) w / (θ₂ (ρ ^ 4) 1 * θ₃ (ρ ^ 4) 1)⟩

def root (ρ : K) : K := ρ * constant true (ρ ^ 4) / constant false (ρ ^ 4)

def ofRoot (κ : K) : K := -(κ ^ 2 + κ⁻¹ ^ 2) / 2

theorem root_eq (n : ρ ≠ 0) : root ρ = ρ * θ₂ (ρ ^ 4) 1 / θ₃ (ρ ^ 4) 1 := by simp [root, constant_eq (pow_ne_zero 4 n), θ₂, θ₃]

theorem point_inv (n : ρ ≠ 0) (b : w ≠ 0) : point ρ w⁻¹ = (point ρ w).turn (-1) := by
  have m := pow_ne_zero 4 n
  unfold point; generalize ρ ^ 4 = q at m
  have e₁ : θ₁ q w⁻¹ = -θ₁ q w := by
    rw [θ₁, θ₁, show -q * w⁻¹ ^ 2 = q / -w ^ 2 by field_simp, θ_div m (by simpa)]; field_simp
  have e₂ : θ₂ q w⁻¹ = θ₂ q w := by
    rw [θ₂, θ₂, show q * w⁻¹ ^ 2 = q / w ^ 2 by field_simp, θ_div m (by simpa)]; field_simp
  simp [Pt.turn, e₁, e₂, θ₃, θ₄, θ_inv, neg_div, ← θ_inv q (-w ^ 2)]

theorem point_period (n : ρ ≠ 0) (b : w ≠ 0) (j : ℤ) : (point ρ ((ρ ^ 4) ^ j * w)).scale (term (ρ ^ 4) (-w ^ 2) j) = point ρ w := by
  have m := pow_ne_zero 4 n
  unfold point; generalize ρ ^ 4 = q at m
  generalize θ₄ q 1 = d, θ₂ q 1 * θ₃ q 1 = c
  have e {α} (a : α ≠ 0) : θ q (α * w ^ 2) = q ^ j ^ 2 * (α * w ^ 2) ^ j * θ q (α * (q ^ j * w) ^ 2) := by
    rw [← θ_shift m (by simp [*]) j, term, two_mul, zpow_add₀ m]; congr 2; ring
  simp only [Pt.scale, θ₁, θ₂, θ₃, θ₄, e m, e (neg_ne_zero.2 m), e one_ne_zero, e (neg_ne_zero.2 one_ne_zero), mul_zpow, term]
  obtain e | e := j.even_or_odd <;> simp only [e.neg_zpow, one_zpow] <;> congr 1 <;> ring

def even (q c w : K) : K := θ (q ^ 2) (c * w ^ 4)
def odd (q c w : K) : K := w ^ 2 * even q (q ^ 2 * c) w

theorem odd_sq (n : q ≠ 0) (a : v ≠ 0) : q ^ 2 * v ^ 2 * odd q (q ^ 2) v = even q 1 v := by
  rw [even, one_mul, ← θ_shift (pow_ne_zero 2 n) (pow_ne_zero 4 a) 1]; simp [odd, even, term]; ring_nf

theorem even_one {c : K} (n : q ≠ 0) (e : c ^ 2 = q ^ 2) : even q c 1 = c * odd q c 1 := by
  have m : c ≠ 0 := by simpa [← e] using pow_ne_zero 2 n
  simpa [even, odd, ← e, sq c, m] using θ_div (pow_ne_zero 2 n) m

variable [CompleteSpace K]
section
variable (h : ‖q‖ < 1) (n : q ≠ 0)
include h n

theorem mixed (α β c d : K) (a : v ≠ 0) (b : w ≠ 0) (m : c ≠ 0 := by simp [*]) (e : α * β = c := by ring) (f : α = β * d := by ring) :
    θ q (α * (v * w) ^ 2) * θ q (β * (v / w) ^ 2) = even q c v * even q d w + q * α * odd q c v * odd q d w := by
  subst e
  have ⟨x, y⟩ := mul_ne_zero_iff.1 m
  rw [θ_mul h n (by simp [x, a, b]) (by simp [y, a, b]), show α * (v * w) ^ 2 * (β * (v / w) ^ 2) = α * β * v ^ 4 by field_simp,
    show α * (v * w) ^ 2 / (β * (v / w) ^ 2) = d * w ^ 4 by rw [f]; field_simp]
  simp only [even, odd]; ring_nf

theorem θ₄_θ₄ (a : v ≠ 0) (b : w ≠ 0) : θ₄ q (v * w) * θ₄ q (v / w) = even q 1 v * even q 1 w - q * odd q 1 v * odd q 1 w := by
  unfold θ₄; linear_combination mixed h n (-1) (-1) 1 1 a b

theorem θ₃_θ₃ (a : v ≠ 0) (b : w ≠ 0) : θ₃ q (v * w) * θ₃ q (v / w) = even q 1 v * even q 1 w + q * odd q 1 v * odd q 1 w := by
  unfold θ₃; linear_combination mixed h n 1 1 1 1 a b

theorem θ₁_θ₁ (a : v ≠ 0) (b : w ≠ 0) : θ₁ q (v * w) * θ₁ q (v / w) = odd q 1 v * even q 1 w - even q 1 v * odd q 1 w := by
  rw [θ₁, θ₁, mul_mul_mul_comm, mixed h n (-q) (-q) (q ^ 2) 1 a b, ← odd_sq n a, odd.eq_1 q 1 v]; field_simp; ring

theorem θ₂_θ₂ (a : v ≠ 0) (b : w ≠ 0) : θ₂ q (v * w) * θ₂ q (v / w) = odd q 1 v * even q 1 w + even q 1 v * odd q 1 w := by
  rw [θ₂, θ₂, mul_mul_mul_comm, mixed h n q q (q ^ 2) 1 a b, ← odd_sq n a, odd.eq_1 q 1 v]; field_simp

theorem squares (a : v ≠ 0) :
    θ₁ q v ^ 2 = odd q 1 v * even q 1 1 - even q 1 v * odd q 1 1 ∧ θ₂ q v ^ 2 = odd q 1 v * even q 1 1 + even q 1 v * odd q 1 1 ∧
    θ₃ q v ^ 2 = even q 1 v * even q 1 1 + q * odd q 1 v * odd q 1 1 ∧ θ₄ q v ^ 2 = even q 1 v * even q 1 1 - q * odd q 1 v * odd q 1 1 := by
  simp [← θ₁_θ₁ h n a one_ne_zero, ← θ₂_θ₂ h n a one_ne_zero, ← θ₃_θ₃ h n a one_ne_zero, ← θ₄_θ₄ h n a one_ne_zero, sq]

variable [CharZero K]

theorem θ₂_ne : θ₂ q 1 ≠ 0 := by simpa [θ₂] using θ_self_ne h n
theorem θ₃_ne : θ₃ q 1 ≠ 0 := by simpa [θ₃] using θ_one_ne h n
theorem θ₄_ne : θ₄ q 1 ≠ 0 := by simpa [θ₄] using θ_neg_one_ne h n

theorem θ₂_sq (a : v ≠ 0) : θ₂ q v ^ 2 = (θ₄ q v ^ 2 * θ₂ q 1 ^ 2 + θ₁ q v ^ 2 * θ₃ q 1 ^ 2) / θ₄ q 1 ^ 2 := by
  rw [eq_div_iff (pow_ne_zero _ (θ₄_ne h n))]; simp only [squares h n a, squares h n one_ne_zero]; ring

theorem θ₃_sq (a : v ≠ 0) : θ₃ q v ^ 2 = (θ₄ q v ^ 2 * θ₃ q 1 ^ 2 + q * θ₁ q v ^ 2 * θ₂ q 1 ^ 2) / θ₄ q 1 ^ 2 := by
  rw [eq_div_iff (pow_ne_zero _ (θ₄_ne h n))]; simp only [squares h n a, squares h n one_ne_zero]; ring

variable (a : v ≠ 0) (b : w ≠ 0)
include a b

theorem add₄ : θ₄ q (v * w) * θ₄ q (v / w) = (θ₄ q v ^ 2 * θ₄ q w ^ 2 - q * θ₁ q v ^ 2 * θ₁ q w ^ 2) / θ₄ q 1 ^ 2 := by
  rw [eq_div_iff (pow_ne_zero _ (θ₄_ne h n)), θ₄_θ₄ h n a b]; simp only [squares h n a, squares h n b, squares h n one_ne_zero]; ring

theorem add₁₁ : θ₁ q (v * w) * θ₁ q (v / w) = (θ₁ q v ^ 2 * θ₄ q w ^ 2 - θ₄ q v ^ 2 * θ₁ q w ^ 2) / θ₄ q 1 ^ 2 := by
  rw [eq_div_iff (pow_ne_zero _ (θ₄_ne h n)), θ₁_θ₁ h n a b]; simp only [squares h n a, squares h n b, squares h n one_ne_zero]; ring

theorem add₁ : θ₁ q (v * w) * θ₄ q (v / w) = (θ₁ q v * θ₄ q v * (θ₂ q w * θ₃ q w) + θ₂ q v * θ₃ q v * (θ₁ q w * θ₄ q w)) / (θ₂ q 1 * θ₃ q 1) := by
  have e {v w} (a : v ≠ 0) (b : w ≠ 0) : θ₁ q (v * w) * θ₄ q (v / w) = _ := (mul_assoc ..).trans (congrArg _ (mixed h n (-q) (-1) q q a b))
  have f {v w} (a : v ≠ 0) (b : w ≠ 0) : θ₂ q (v * w) * θ₃ q (v / w) = _ := (mul_assoc ..).trans (congrArg _ (mixed h n q 1 q q a b))
  have e' {v} (a : v ≠ 0) := And.intro (e a one_ne_zero) (f a one_ne_zero)
  simp only [mul_one, div_one] at e'
  rw [eq_div_iff (mul_ne_zero (θ₂_ne h n) (θ₃_ne h n)), e a b]; simp only [e' a, e' b, e' one_ne_zero, even_one n rfl]; ring

theorem add₂ : θ₂ q (v * w) * θ₄ q (v / w) = (θ₂ q v * θ₄ q v * (θ₂ q w * θ₄ q w) + θ₁ q v * θ₃ q v * (θ₁ q w * θ₃ q w)) / (θ₂ q 1 * θ₄ q 1) := by
  have e {v w} (a : v ≠ 0) (b : w ≠ 0) : θ₂ q (v * w) * θ₄ q (v / w) = _ := (mul_assoc ..).trans (congrArg _ (mixed h n q (-1) (-q) (-q) a b))
  have f {v w} (a : v ≠ 0) (b : w ≠ 0) : θ₁ q (v * w) * θ₃ q (v / w) = _ := (mul_assoc ..).trans (congrArg _ (mixed h n (-q) 1 (-q) (-q) a b))
  have e' {v} (a : v ≠ 0) := And.intro (e a one_ne_zero) (f a one_ne_zero)
  simp only [mul_one, div_one] at e'
  rw [eq_div_iff (mul_ne_zero (θ₂_ne h n) (θ₄_ne h n)), e a b]; simp only [e' a, e' b, e' one_ne_zero, even_one n (neg_sq q)]; ring

theorem add₃ : θ₃ q (v * w) * θ₄ q (v / w) =
    (θ₃ q v * θ₄ q v * (θ₃ q w * θ₄ q w) + q * (θ₁ q v * θ₂ q v) * (θ₁ q w * θ₂ q w)) / (θ₃ q 1 * θ₄ q 1) := by
  have e {v w} (a : v ≠ 0) (b : w ≠ 0) : θ₃ q (v * w) * θ₄ q (v / w) = _ := mixed h n 1 (-1) (-1) (-1) a b
  have z : odd q (-1) 1 = 0 := by simp [odd, even, θ_neg_self (pow_ne_zero 2 n)]
  have f {v} (a : v ≠ 0) : θ₁ q v * θ₂ q v = odd q (-1) v * even q (-1) 1 := by
    have := mixed h n (-q) q (q ^ 2 * -1) (-1) a one_ne_zero
    rw [z, mul_one, div_one] at this
    rw [θ₁, θ₂, odd]; linear_combination v ^ 2 * this
  have e' {v} (a : v ≠ 0) := e a one_ne_zero
  simp only [mul_one, div_one] at e'
  rw [eq_div_iff (mul_ne_zero (θ₃_ne h n) (θ₄_ne h n)), e a b]; simp only [e' a, e' b, e' one_ne_zero, f a, f b, z]; ring

end
variable [CharZero K] (h : ‖ρ‖ < 1) (n : ρ ≠ 0)
include h n

theorem constants_ne : θ₂ (ρ ^ 4) 1 ≠ 0 ∧ θ₃ (ρ ^ 4) 1 ≠ 0 ∧ θ₄ (ρ ^ 4) 1 ≠ 0 :=
  have l := norm_pow_lt h 4; have m := pow_ne_zero 4 n
  ⟨θ₂_ne l m, θ₃_ne l m, θ₄_ne l m⟩

theorem root_ne : root ρ ≠ 0 := by simp [root_eq n, constants_ne h n, n]

theorem point_one : point ρ 1 = ⟨1, 0, 1⟩ := by simp [point, constants_ne h n, θ₁, θ_neg_self (pow_ne_zero 4 n)]

theorem ofRoot_sq_ne : ofRoot (root ρ) ^ 2 ≠ 1 := by
  have ⟨_, _, z⟩ := constants_ne h n
  have e : (θ₄ (ρ ^ 4) 1 ^ 2) ^ 2 = (θ₃ (ρ ^ 4) 1 ^ 2) ^ 2 - ρ ^ 4 * (θ₂ (ρ ^ 4) 1 ^ 2) ^ 2 := by
    simp only [squares (norm_pow_lt h 4) (pow_ne_zero 4 n) one_ne_zero]; ring
  refine fun f => pow_ne_zero 2 (pow_ne_zero 2 (pow_ne_zero 2 z)) ?_
  rw [ofRoot, root_eq n] at f; field_simp at f
  rw [e]; linear_combination f

theorem point_lies (a : v ≠ 0) : (point ρ v).Lies (ofRoot (root ρ)) := by
  have ⟨_, _, _⟩ := constants_ne h n
  have l := norm_pow_lt h 4; have m := pow_ne_zero 4 n
  simp only [Pt.Lies, point, ofRoot, root_eq n, div_pow, mul_pow, θ₂_sq l m a, θ₃_sq l m a]; field_simp; ring

theorem point_segre (a : v ≠ 0) (b : w ≠ 0) (i j) : (point ρ v).segre (point ρ w) i j = (point ρ (v * w)).x i * (point ρ (v / w)).x j := by
  have l := norm_pow_lt h 4; have m := pow_ne_zero 4 n
  have e {w} (b : w ≠ 0) : (point ρ v).segre (point ρ w) 1 0 = (point ρ (v * w)).x₁ * (point ρ (v / w)).x₀ := by
    simp [Pt.segre, point]; linear_combination -ρ / θ₄ (ρ ^ 4) 1 ^ 2 * add₁ l m a b
  fin_cases i <;> fin_cases j
  · simp [Pt.segre, point]; linear_combination -1 / θ₄ (ρ ^ 4) 1 ^ 2 * add₄ l m a b
  · have := e (inv_ne_zero b)
    simp [Pt.segre, point_inv n b, div_eq_mul_inv] at this ⊢; linear_combination this
  · exact e b
  · simp [Pt.segre, point]; linear_combination -ρ ^ 2 / θ₄ (ρ ^ 4) 1 ^ 2 * add₁₁ l m a b

theorem point_add (a : v ≠ 0) (b : w ≠ 0) : (point ρ v).add (ofRoot (root ρ)) (point ρ w) = (point ρ (v * w)).scale (point ρ (v / w)).x₀ := by
  refine Pt.ext ((point_segre h n a b 0 0).trans (mul_comm ..)) ((point_segre h n a b 1 0).trans (mul_comm ..)) ?_
  have ⟨_, _, _⟩ := constants_ne h n
  have l := norm_pow_lt h 4; have m := pow_ne_zero 4 n
  simp only [Pt.add, Pt.scale, point, ofRoot, root_eq n]
  generalize e : ρ ^ 4 = q at *
  symm
  calc _ = θ₂ q (v * w) * θ₄ q (v / w) * (θ₃ q (v * w) * θ₄ q (v / w)) / (θ₂ q 1 * θ₃ q 1 * θ₄ q 1 ^ 2) := by ring
    _ = (θ₂ q v * θ₃ q v * θ₂ q w * θ₃ q w * (θ₄ q v ^ 2 * θ₄ q w ^ 2 + q * θ₁ q v ^ 2 * θ₁ q w ^ 2) + θ₁ q v * θ₄ q v * θ₁ q w * θ₄ q w *
      (θ₃ q v ^ 2 * θ₃ q w ^ 2 + q * θ₂ q v ^ 2 * θ₂ q w ^ 2)) / (θ₂ q 1 * θ₃ q 1 * θ₄ q 1 ^ 2) ^ 2 := by rw [add₂ l m a b, add₃ l m a b]; ring
    _ = _ := by rw [θ₂_sq l m a, θ₂_sq l m b, θ₃_sq l m a, θ₃_sq l m b]; subst e; field_simp; ring

theorem uniformises : IsThetaUniformisation (ofRoot (root ρ)) fun w : Kˣ => point ρ w where
  lies w := point_lies h n w.ne_zero
  one := point_one h n
  inv w := by simpa using point_inv n w.ne_zero
  segre v w := by simpa using point_segre h n v.ne_zero w.ne_zero
  add v w := by simpa using point_add h n v.ne_zero w.ne_zero

end SteinbergRankThree.Isogeny.Jacobi
