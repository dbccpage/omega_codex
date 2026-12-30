import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.CornerTwists

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior
open Filter
open FormsAsCovers.Summit.Products.Lat (grid)
open FormsAsCovers.Summit.Strong (Course smalls rowCount)
variable {P ι τ : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {W : Products.Lat.Stage F}
  {S : Products.Generic.Site W} {Z : W.Sub} {all : τ → Products.Lat.Point}

abbrev course (c h w : rows F) (label : Products.Lat.Point) (lag drift : smalls F) (pos : S.g.Pos)
    (slow : S.g .slow = 1 ∧ point c .slow = 0 ∧ point h .slow = 0 ∧ point (h + w) .slow = 0) (mem : ∀ r ≤ 2 * d + 2, ∀ j ≤ rowCount d, letI x := point c + r • point (h + w) + j • point h
      Products.Generic.IsFamily S.L (S.add x).g (fun _ => Z) ∧ ∃ k, all k = x) : Course S Z all :=
  ⟨point c, point h, point (h + w), label, ⟨_, (tiny c).2⟩, ⟨_, (tiny h).2⟩, lag, drift, pos, slow, fun r j m => mem _ (by omega) j (Finset.mem_Icc.1 m).2⟩

omit [NeZero d] in
theorem Box.exists_row {q N u₁ u₂ q₂ : ℕ} {m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂} (B : Box S q N (grid u₁ 1 0 0) (grid u₂ 0 1 0) m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂) (pos : 0 < q₂)
    (mesh : q ∣ q₂ ∧ u₁ ∣ q₂ ∧ u₂ ∣ q₂) (small : θ₁ ≤ 1 ∧ θ₂ ≤ 1) {i j a b} (allows : B.Allows i j a) (up : b + 1 < q) :
    ∃ k : Finset.Iic q₂ × Finset.Iio q₂, grid q₂ k.1 k.2 0 = grid q a b 0 + (j • grid u₁ 1 0 0 + B.t • grid u₂ 0 1 0) := by
  have finer {u} (k : u ∣ q₂) (a b) : ∃ x y, grid u a b 0 = grid q₂ x y 0 := k.elim fun v e => ⟨_, _, e ▸ grid_mul (Nat.pos_of_mul_pos_left (e ▸ pos)) u a b⟩
  obtain ⟨x, y, e⟩ : ∃ x y, grid q₂ x y 0 = grid q a b 0 + (j • grid u₁ 1 0 0 + B.t • grid u₂ 0 1 0) := by
    obtain ⟨⟨_, _, p⟩, ⟨_, _, r⟩, _, _, s⟩ := And.intro (finer mesh.1 a b) (And.intro (finer mesh.2.1 1 0) (finer mesh.2.2 0 1))
    generalize B.t = t
    rw [p, r, s, smul_grid, smul_grid, add_grid, add_grid]; exact ⟨_, _, rfl⟩
  have q0 : (0 : ℝ) < q := mod_cast up.pos
  have p0 : (0 : ℝ) < q₂ := mod_cast pos
  have first : (x / q₂ : ℝ) = a / q + j * (u₁ : ℝ)⁻¹ := by simpa [grid, Products.Lat.Dir.by] using congrArg (fun p : Products.Lat.Point => (p .one : ℝ)) e
  have second : (y / (2 * q₂) : ℝ) = b / (2 * q) + B.t * ((u₂ : ℝ)⁻¹ * 2⁻¹) := by simpa [grid, Products.Lat.Dir.by] using congrArg (fun p : Products.Lat.Point => (p .two : ℝ)) e
  have left : B.s * (u₁ : ℝ)⁻¹ ≤ θ₁ * (q : ℝ)⁻¹ := by simpa [grid, Products.Lat.Dir.by] using B.small .one
  have right : B.t * ((u₂ : ℝ)⁻¹ * 2⁻¹) ≤ θ₂ * ((q : ℝ)⁻¹ * 2⁻¹) := by simpa [grid, Products.Lat.Dir.by] using B.small .two
  refine ⟨(⟨x, Finset.mem_Iic.2 (Nat.cast_le.1 ((div_le_one p0).1 ?_))⟩, ⟨y, Finset.mem_Iio.2 (Nat.cast_lt.1 ((div_lt_one p0).1 ?_))⟩), e⟩
  · obtain ⟨lt, rfl⟩ | ⟨-, le, rfl⟩ := allows
    · grw [first, left, small.1, ← div_eq_mul_inv, ← add_div, div_le_one q0]; exact mod_cast lt
    rw [first, Nat.cast_zero, zero_mul, add_zero, div_le_one q0]; exact mod_cast le
  refine lt_of_le_of_lt ?_ ((div_lt_one q0).2 (show (b + 1 : ℝ) < q from mod_cast up))
  grw [show (y / q₂ : ℝ) = 2 * (y / (2 * q₂)) by field_simp, second, right, small.2]; exact le_of_eq (by field_simp)

omit [NeZero d] in
theorem rounds_add {p : Products.Lat.Point} {T x n Q} (r : (S.add p).Rounds all T x n Q) : S.Rounds (p + all ·) T x n Q := by
  refine r.imp_right (.imp fun π h k => ?_)
  replace h := h k
  rwa [show (S.add p).add (all k) = S.add (p + all k) from congrArg (Products.Generic.Site.mk _ _ _) (add_assoc ..)] at h

end FormsAsCovers.Summit.Prime.Interior
