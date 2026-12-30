import Gln.GaussianModel.FormsAsCovers.MainTheorem.Products.TestFunctionals.Defs

namespace FormsAsCovers.Summit.Products.Lat

open Grand.Limit

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Frame ι X H}

theorem Frame.Bounds.smul {w τ A C} {c : ι → ℝ} (h : F.Bounds w τ A) (pos : 0 < C) (le : ∀ n, |c n| ≤ C) : F.Bounds w (fun n => c n • τ n) (C * A) :=
  ⟨h.plain, mul_nonneg pos.le h.nonneg, h.le.mono fun _ h κ p ε q => (h κ p (ε / C) (div_pos q pos)).mono fun n h _ _ _ fine tame =>
    (abs_mul ..).trans_le ((mul_le_mul (le n) (h fine tame) (abs_nonneg _) pos.le).trans_eq (by field_simp))⟩

end FormsAsCovers.Summit.Products.Lat
