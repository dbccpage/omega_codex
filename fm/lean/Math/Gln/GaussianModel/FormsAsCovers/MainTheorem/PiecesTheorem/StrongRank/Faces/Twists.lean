import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.ReadRow

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior.Sited
open FormsAsCovers.Summit.Products.Lat (grid Dir)
open FormsAsCovers.Summit.Products.Rough (convex_of)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {𝒬 : Term.Query E}
  {I : Numbers} {π : Term.TestConstants d F.r₁} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H} {β : ι → ℕ} {x : 𝒬.Spot} (s : Sited I π D₁ D₂ z₁ z₂ β x)

def drift (U : s.B.Use) : Summit.Strong.smalls F := ⟨_, (s.f.ν + (I.N + boxShift X I.N + boxRowCount X I.N) • U.ν).2⟩

abbrev column (lead : ℕ) : Products.Lat.Point := grid (I.q₀ * (I.k * I.T)) lead 0 0 + s.B.s • grid I.u₁ 1 0 0

theorem column_eq : s.column (I.k + (d + 1)) = Dir.one.by s.place.later.1 := by rw [column, s.shift_eq, s.later]; ext1 i; cases i <;> simp [grid, Dir.by, add_comm]

variable {s} in
theorem tiny_row {U : s.B.Use} {ν} (e : U.κ = s.κ + ν) (n) : term n (tiny U.row) = (s.drift U).1 n + term n ν := by
  change _ = term n (s.f.ν + _) + _
  rw [s.twist.1]; simp only [map_add, map_nsmul, tiny_flat, U.plain, e, map_zero]; module

variable {s} in
theorem dom_drift {U : s.B.Use} {ν μ} {k : ℕ} {K : ℝ} (e : U.κ = s.κ + k • ν) (sum : U.ν = ν + μ) (le : k ≤ K) (n) :
    Transport.Dom (X.self.all.rich H) (K • U.ν.1 n) ((s.drift U).1 n - (tiny U.row).1 n) := by
  change Transport.Dom _ (K • term n U.ν) (_ - term n (tiny U.row))
  rw [tiny_row e, sub_add_cancel_left]
  exact (Summit.Strong.dom_of (Y := X.self) (g := term n (k • ν)) ((k • ν).2.2 n).1 (convex_of (convex_plus (a := (K - k) • term n ν) (b := K • term n μ)
    ((ν.2.2 n).1.const_mul (sub_nonneg.2 le)) ((μ.2.2 n).1.const_mul (k.cast_nonneg.trans le))) (by rw [sum, map_add, map_nsmul]; module))).neg

variable {s} in
theorem twist_eq {R : s.QuotientReading} {ν label g} (e : R.U.κ = s.κ + ν) (row : R.U.after (boxRowCount X I.N) 0 = label + g) (n) :
    (R.course label (s.drift R.U)).twist n = -value n (flat (g, ν)) := by
  rw [R.U.after_eq, zero_smul, add_zero, ← map_nsmul] at row
  change degree F n label + _ - (degree F n (point R.U.row) + term n (tiny R.U.row)) = _
  rw [tiny_row e, show point R.U.row = _ from row, value_flat, map_add]; abel

variable {lead : ℕ} (suit : I.Suit X lead)

include suit in
theorem row_eq (b) : grid (I.q₀ * (I.k * I.T)) (left X I lead + boxRowCount X I.N * (I.k * I.T + 1)) b 0 + (s.B.s • grid I.u₁ 1 0 0 + s.B.t • grid I.u₂ 0 1 0) =
    s.B.corner b + s.column lead + (I.A + lead) • I.k • grid (I.q₀ * (I.k * I.T)) I.T 0 0 := by
  have e (q) : grid q (lead * (I.k * I.T + 1) + I.A * (I.k * I.T)) b 0 = grid q 0 b 0 + grid q lead 0 0 + (I.A + lead) • I.k • grid q I.T 0 0 := by
    simp only [smul_grid, add_grid]; congr 1; ring
  rw [(s.rooms row_lt suit.large.1).2.1, e]; dsimp only [Box.corner, column]; abel

theorem back_eq (n) : value n (flat ((I.A + lead) • I.k • grid (I.q₀ * (I.k * I.T)) I.T 0 0, s.back lead)) = (I.A + lead) • I.k • value n s.f.layout.v := by
  simp only [back, value_flat, map_nsmul, smul_add]

theorem twist_second (mesh c n) : ((s.onSpot suit (s.second suit c) mesh).course (cond c (Dir.one.by 1) 0) (s.drift (s.second suit c))).twist n =
    -F.deg (s.B.corner (s.f.b + boxRowCount X I.N * (s.f.y + s.f.y))) n := by
  refine (twist_eq (R := s.onSpot suit (s.second suit c) mesh) (g := s.B.corner (s.f.b + boxRowCount X I.N * (s.f.y + s.f.y))) (add_zero _).symm ?_ n).trans
    (by rw [value_flat, map_zero, add_zero]; rfl)
  have q0 : I.q₀ * (I.k * I.T) ≠ 0 := by have := s.f.room; omega
  have e {q : ℕ} (q0 : q ≠ 0) : cond c (Dir.one.by 1) 0 = grid q (cond c q 0) 0 0 := by cases c <;> simp [grid, Dir.by, q0]
  rw [e q0, ← add_assoc, add_grid]; simp [Box.Use.after]

theorem twist_first (k mesh fine N n) : ((s.onSide suit k mesh fine N).course (grid 𝒬.M.q' 0 (s.place.side.row k) 0 + s.column lead) (s.drift (s.first suit k))).twist n =
    -((I.A + lead) • I.k • value n s.f.layout.v) :=
  (twist_eq (R := s.onSide suit k mesh fine N) rfl (by rw [congrArg (· + s.column lead) (s.corner.2 k), ← s.row_eq suit]; simp [Box.Use.after]) n).trans (congrArg _ (s.back_eq n))

theorem twist_double (mesh n) : ((s.onSpot suit (s.double suit) mesh).course (s.column lead) (s.drift (s.double suit))).twist n =
    -((I.A + lead) • I.k • value n s.f.layout.v) + -F.deg (s.B.corner (s.f.b + boxRowCount X I.N * (s.f.y + s.f.y))) n := by
  refine (twist_eq (R := s.onSpot suit (s.double suit) mesh) (g := (I.A + lead) • I.k • grid (I.q₀ * (I.k * I.T)) I.T 0 0 + s.B.corner (s.f.b + boxRowCount X I.N * (s.f.y + s.f.y))) rfl ?_ n).trans ?_
  · rw [← add_assoc (s.column lead), ← add_rotate (s.B.corner _), ← s.row_eq suit]; simp [Box.Use.after]
  rw [← s.back_eq, value_flat, value_flat, ← neg_add, add_right_comm]; exact congrArg (fun a => -(a + _)) (F.deg_add ..)

end FormsAsCovers.Summit.Prime.Interior.Sited
