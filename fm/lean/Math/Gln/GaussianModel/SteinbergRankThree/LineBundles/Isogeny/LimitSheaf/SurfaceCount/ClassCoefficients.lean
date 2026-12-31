import Gln.GaussianModel.SteinbergRankThree.LineBundles.Isogeny.LimitSheaf.SurfaceCount.Lines
noncomputable section
namespace SteinbergRankThree.Isogeny.Limit.Planes
open Finset Matrix
open scoped UpperHalfPlane
variable {τ : Bool → ℍ} {ι : Type} [Fintype ι] (q : Pair ι) (g g' : Bool → Matrix ι ι ℝ) {T : ℝ}

def coefs : Kind → ℝ := coef q fun f => entry (g f)

def real (M : Bool → Matrix ι ι ℤ) (f : Bool) : Matrix ι ι ℝ := (M f).map (↑)

def tail (T : ℝ) (g : Bool → Matrix ι ι ℝ) : ℝ := min (size g ^ 3 / T) (size g ^ 2)

theorem size_nonneg : 0 ≤ size g := by unfold size; positivity

theorem abs_le_size (f j k) : |g f j k| ≤ size g := by
  simp only [size, ← Fintype.sum_prod_type']
  exact single_le_sum (f := fun p : Bool × ι × ι => |g p.1 p.2.1 p.2.2|) (by simp) (mem_univ (f, j, k))

theorem tail_nonneg (p : 0 < T) : 0 ≤ tail T g := by have := size_nonneg g; unfold tail; positivity

theorem tail_eq (p : 0 < T) (h : T ≤ size g) : tail T g = size g ^ 2 := min_eq_right (by rw [le_div_iff₀ p, pow_succ _ 2]; gcongr)

theorem entry_real (M f) (s t : ι → ℤ) : (s ⬝ᵥ M f *ᵥ t : ℤ) = entry (real M f) s t := by simp [entry, real, dotProduct, mulVec, Finset.mul_sum, mul_assoc]

theorem entry_sub (f s t) : entry (g f) s t - entry (g' f) s t = entry ((g - g') f) s t := by simp [entry, mul_sub, sub_mul]

theorem coefs_real (x) (L : Bundle τ ι) (κ) : (ofBundle q x L).1 κ = coefs q (real L.M) κ := by cases κ <;> simp [ofBundle, coefs, coef, entry_real]

theorem coefs_sub (κ) : coefs q g κ - coefs q g' κ = coefs q (g - g') κ := by
  cases κ <;> simp only [coefs, coef, three, ← entry_sub] <;> split_ifs <;> ring

theorem det_eq : q.det g = vol (coefs q g) := by simp only [Pair.det, vol, coefs, coef, three]; split_ifs <;> ring

theorem sum_coefs (N : Numbers ι) (κ) : ∑ i, N.r i * coefs q (N.g i) κ = ∑ a, coefs q (real (N.M a)) κ := by
  have this (f s t) : ∑ i, N.r i * entry (N.g i f) s t = ∑ a, entry (real (N.M a) f) s t := by
    simp only [entry, Finset.mul_sum]
    rw [← sum_comm_cycle, eq_comm, ← sum_comm_cycle]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
    simp only [real, Matrix.map_apply, ← Finset.sum_mul, ← Finset.mul_sum, ← N.sum_g]
    simp only [Finset.sum_mul, Finset.mul_sum]; exact sum_congr rfl fun _ _ => by ring
  cases κ <;> simp only [coefs, coef, three] <;> split_ifs <;> simp [mul_add, sum_add_distrib, this]

theorem sum_vol (N : Numbers ι) (A : Kind → ℝ) :
    ∑ i, N.r i * vol (A + coefs q (N.g i)) - ∑ a, vol (A + coefs q (real (N.M a))) = N.after q.det - N.before q.det := by
  have this (g) : vol (A + coefs q g) = vol A + ∑ κ, deg κ A * coefs q g κ + q.det g := by simp [det_eq, sum_kind, vol, deg]; ring
  simp only [this, sum_kind, mul_add, sum_add_distrib, mul_left_comm (N.r _), ← Finset.mul_sum, ← Finset.sum_mul, sum_coefs, N.sum_r, sum_const,
    card_univ, nsmul_eq_mul, add_sub_add_left_eq_sub]
  rfl

theorem abs_vol_sub {x y : Kind → ℝ} {M d : ℝ} (a : ∀ κ, |x κ| ≤ M) (b : ∀ κ, |y κ| ≤ M) (h : ∀ κ, |x κ - y κ| ≤ d) : |vol x - vol y| ≤ 6 * M * d := by
  have p := (abs_nonneg _).trans (a .row)
  have this (κ κ') : |x κ * x κ' - y κ * y κ'| ≤ M * d + M * d := by
    rw [show x κ * x κ' - y κ * y κ' = x κ * (x κ' - y κ') + y κ' * (x κ - y κ) by ring]
    grw [abs_add_le, abs_mul, abs_mul, a, b, h, h]
  simp only [abs_le, vol] at this ⊢
  constructor <;> linarith [this .row .col, this .row .diag, this .col .diag]

structure Bound (B : ℝ) : Prop where
  one : 1 ≤ B
  entry {g : Bool → Matrix ι ι ℝ} {μ : ℝ} : 0 ≤ μ → (∀ f j k, |g f j k| ≤ μ) → ∀ f κ κ', |entry (g f) (dir q κ) (dir q κ')| ≤ B * μ

theorem exists_bound : ∃ B : ℕ, Bound q B := by
  obtain ⟨B, h⟩ := Finite.exists_le fun p : Kind × Kind => ⌈∑ j, ∑ k, |(dir q p.1 j : ℝ)| * |(dir q p.2 k : ℝ)|⌉₊
  refine ⟨B + 1, by simp, fun p l f κ κ' => ?_⟩
  grw [← Nat.ceil_le.1 ((h (κ, κ')).trans (B.le_add_right 1)), entry, abs_sum_le_sum_abs, Finset.sum_mul]
  refine sum_le_sum fun j _ => ?_
  grw [abs_sum_le_sum_abs, Finset.sum_mul]
  refine sum_le_sum fun k _ => ?_
  grw [abs_mul, abs_mul, l, mul_right_comm]

variable {q g}

theorem Bound.coefs {B μ : ℝ} (h : Bound q B) (p : 0 ≤ μ) (l : ∀ f j k, |g f j k| ≤ μ) (κ) : |coefs q g κ| ≤ 2 * (B * μ) := by
  have a := h.entry p l q.f .row .row
  have b := h.entry p l q.f .row .col
  have c := h.entry p l q.f' .col .col
  cases κ <;> simp only [Planes.coefs, coef, three, dir] at a b c ⊢ <;> grind
