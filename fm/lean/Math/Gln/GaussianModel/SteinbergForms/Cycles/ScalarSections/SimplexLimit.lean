import Gln.GaussianModel.SteinbergForms.Variety.Cell

namespace SteinbergForms.Scalar

structure Shape (G : DimGroup) where
  (lo hi : Cell G)
  (γ α : ℕ → Cell G)
  ne_zero : lo ≠ 0
  peak_le : hi.peak ≤ 1
  lo_le (n) : lo ≤ γ n
  inside (n) : (γ n).Inside (α n)
  le_hi (n) : α n ≤ hi
  sub_le (n) (j r : ℕ) : (j + r : ℝ) • γ n - (j : ℝ) • γ n ≤ (r : ℝ) • γ n

end SteinbergForms.Scalar
