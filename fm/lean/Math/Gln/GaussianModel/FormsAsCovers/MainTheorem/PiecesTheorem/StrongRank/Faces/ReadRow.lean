import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.QuotientRanks

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior.Sited
open FormsAsCovers.Summit.Products.Lat (grid Dir)
open FormsAsCovers.Summit.Products.Rough (convex_of)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F} {𝒬 : Term.Query E}
  {I : Numbers} {π : Term.TestConstants d F.r₁} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H} {β : ι → ℕ} {x : 𝒬.Spot} (s : Sited I π D₁ D₂ z₁ z₂ β x)

structure Reads (U : s.B.Use) (label : Products.Lat.Point) : Prop where
  sides : (U.i → U.x = I.k * I.T) ∧ (U.e = false → U.y = I.k * I.T)
  half : U.u ≤ U.x ∧ U.v ≤ U.y
  low : ∃ g ≤ (2 * I.M + I.A + 1) • point U.step, U.after 0 0 = label + g

variable {lead : ℕ} (suit : I.Suit X lead)
include suit

theorem shifts_le : s.B.s • grid I.u₁ 1 0 0 ≤ grid (I.q₀ * (I.k * I.T)) 1 0 0 ∧ s.B.t • grid I.u₂ 0 1 0 ≤ grid (I.q₀ * (I.k * I.T)) 0 1 0 :=
  have one := suit.small.2.2.trans one_half_lt_one.le
  ⟨fun i => NNRat.cast_le.1 ((s.B.small i).1.trans (mul_le_of_le_one_left (by positivity) one)),
    fun i => NNRat.cast_le.1 ((s.B.small i).2.trans (mul_le_of_le_one_left (by positivity) (suit.small.2.1.trans one)))⟩

theorem reads_second (c : Bool) : s.Reads (s.second suit c) (cond c (Dir.one.by 1) 0) := by
  refine ⟨⟨nofun, fun _ => s.steps.1⟩, ⟨le_rfl, le_rfl⟩, s.B.corner s.f.b, (add_le_add le_rfl (s.shifts_le suit).2).trans ?_, ?_⟩
  · rw [point_flat, add_grid, smul_grid]; exact grid_mono le_rfl (by change _ ≤ _ * s.f.y; rw [s.steps.1]; nlinarith only [s.steps.1, s.steps.2.1, s.f.pos.1])
  have q0 : I.q₀ * (I.k * I.T) ≠ 0 := by have := s.f.room; omega
  have e {q : ℕ} (q0 : q ≠ 0) : cond c (Dir.one.by 1) 0 = grid q (cond c q 0) 0 0 := by cases c <;> simp [grid, Dir.by, q0]
  rw [e q0, ← add_assoc, add_grid]; simp [Box.Use.after]

theorem exists_rest {p} (le : p ≤ grid (I.q₀ * (I.k * I.T)) lead 0 0 + s.B.s • grid I.u₁ 1 0 0) : ∃ g ≤ grid (I.q₀ * (I.k * I.T)) ((2 * I.M + I.A + 1) * (I.k * I.T)) 0 0, ∀ b,
    grid (I.q₀ * (I.k * I.T)) (left X I lead) b 0 + (s.B.s • grid I.u₁ 1 0 0 + s.B.t • grid I.u₂ 0 1 0) = p + g + s.B.corner b := by
  obtain ⟨-, -, top, low⟩ := s.rooms row_lt suit.large.1
  obtain ⟨g, e⟩ := exists_add_of_le (le.trans (add_le_add (grid_mono low le_rfl) le_rfl))
  refine ⟨g, (le_add_self.trans e.ge).trans ((add_le_add le_rfl (s.shifts_le suit).1).trans ((add_grid ..).trans_le (grid_mono top le_rfl))), fun b => ?_⟩
  rw [← e, add_add_add_comm, add_grid, add_zero, zero_add]

theorem reads_first (k) {p} (le : p ≤ grid (I.q₀ * (I.k * I.T)) lead 0 0 + s.B.s • grid I.u₁ 1 0 0) : s.Reads (s.first suit k) (grid 𝒬.M.q' 0 (s.place.side.row k) 0 + p) := by
  obtain ⟨g, le, e⟩ := s.exists_rest suit le
  refine ⟨⟨fun _ => rfl, nofun⟩, ⟨s.f.pos.1.trans_eq s.steps.1, le_rfl⟩, g, le.trans (smul_grid _ _ _ 0).ge, ?_⟩
  rw [s.corner.2, Box.Use.after_eq, zero_smul, zero_smul, add_zero, add_zero]; exact (e _).trans (add_rotate ..).symm

theorem reads_double {p} (le : p ≤ grid (I.q₀ * (I.k * I.T)) lead 0 0 + s.B.s • grid I.u₁ 1 0 0) : s.Reads (s.double suit) p := by
  have y0 := s.f.pos.1.trans_eq s.steps.1
  obtain ⟨g, le, e⟩ := s.exists_rest suit le
  refine ⟨⟨fun _ => rfl, fun _ => s.steps.1⟩, ⟨y0, le_rfl⟩, g + s.B.corner s.f.b, (add_le_add le (add_le_add le_rfl (s.shifts_le suit).2)).trans ?_, ?_⟩
  · rw [point_flat, add_grid, add_grid, smul_grid]; exact grid_mono le_rfl (by change _ ≤ _ * s.f.y; rw [s.steps.1]; nlinarith only [s.steps.2.1, y0])
  rw [Box.Use.after_eq, zero_smul, zero_smul, add_zero, add_zero]; exact (e _).trans (add_assoc ..)

omit suit
variable {s}

theorem QuotientReading.step_add (R : s.QuotientReading) (label drift) {n} : (R.course label drift).step n + value n R.U.w = value n (R.U.step + R.U.w) := by rw [map_add, value_flat]; rfl

theorem QuotientReading.round (R : s.QuotientReading) (label drift) {n} {a : Deg H} (k : Cvx (R.U.ν.1 n - a).1) : Cvx ((R.course label drift).step n - a).1 :=
  convex_of (convex_plus (F.convex_deg (point R.U.step) n) k) (by rw [add_sub_assoc]; rfl)

variable {R : s.QuotientReading} {label : Products.Lat.Point} (k : s.Reads R.U label)
include k

theorem Reads.below {K : ℝ} (le : (2 * I.M + I.A + 1 + 2 * boxRowCount X I.N : ℕ) ≤ K) : ∃ g : Products.Lat.Point, (∀ i, g i ≤ K * point R.U.step i) ∧ R.U.after 0 0 = label + g :=
  k.low.imp fun g => .imp_left fun l i => by grw [l i, ← le, ← Nat.le_add_right (2 * I.M + I.A + 1) (2 * boxRowCount X I.N)]; simp

theorem Reads.width {t : ℚ≥0} (le : t ≤ (2 * I.q₀ : ℚ≥0)⁻¹) (i : Fin 2) (e : (cond R.U.e (some 1) (cond R.U.i none (some 0))).getD i = i) : t ≤ point R.U.step (![.two, .one] i) := by
  have y0 : ((I.k * I.T : ℕ) : ℚ≥0) ≠ 0 := mod_cast (s.f.pos.1.trans_eq s.steps.1).ne'
  have side := R.U.side
  rw [point_flat]; dsimp only; fin_cases i
  · rw [k.sides.2 (by revert e; cases R.U.e <;> simp)]
    generalize R.U.x = a; generalize I.k * I.T = y at y0
    exact le.trans_eq (by simp [grid, Dir.by]; field_simp)
  rw [k.sides.1 (by revert e side; cases R.U.e <;> cases R.U.i <;> simp)]
  generalize R.U.y = a; generalize I.k * I.T = y at y0
  grw [le, mul_inv, two_inv_lt_one.le]; exact le_of_eq (by simp [grid, Dir.by]; field_simp)

theorem Reads.dom {drift : Summit.Strong.smalls F} {n} {K L : ℝ} (le : (2 * I.M + I.A + 1 + 2 * boxRowCount X I.N : ℕ) ≤ K ∧ L ≤ K)
    (small : Transport.Dom (X.self.all.rich H) (L • term n R.U.ν) (drift.1 n - term n (tiny R.U.row))) :
    Transport.Dom (X.self.all.rich H) (K • (R.course label drift).step n) ((R.course label drift).twist n) := by
  obtain ⟨g, low, e⟩ := k.low
  obtain ⟨p, sum⟩ := exists_add_of_le (add_le_add low (nsmul_le_nsmul_right (show point (R.U.step + R.U.w) ≤ 2 • point R.U.step by
    rw [map_add, R.U.has.1, two_nsmul]; exact add_le_add le_rfl (grid_mono k.half.1 k.half.2)) (boxRowCount X I.N)))
  replace e : point R.U.row = label + (g + boxRowCount X I.N • point (R.U.step + R.U.w)) := by
    rw [← add_assoc, ← e, R.U.after_eq, zero_smul, zero_smul, add_zero, add_zero, map_add, map_nsmul]; rfl
  generalize g + boxRowCount X I.N • point (R.U.step + R.U.w) = g at sum e
  replace sum := congrArg (degree F n) sum
  simp only [map_add (degree F n), map_nsmul] at sum
  have cv (g) : Cvx (degree F n g).1 := F.convex_deg g n
  have times {a : Deg H} {s t : ℝ} (x : Cvx a.1) (l : s ≤ t) : Cvx ((t - s) • a).1 := x.const_mul (sub_nonneg.2 l)
  have rest := convex_plus (convex_plus (times (cv (point R.U.step)) le.1) (times (a := term n R.U.ν) (R.U.ν.2.2 n).1 le.2)) (cv p)
  rw [eq_sub_of_add_eq' sum.symm] at rest
  change Transport.Dom _ (K • (degree F n (point R.U.step) + term n R.U.ν)) (degree F n label + drift.1 n - (degree F n (point R.U.row) + term n (tiny R.U.row)))
  rw [e, map_add (degree F n)]
  have both {a b : Deg H} (x : Cvx (a + b).1) (y : Cvx (a - b).1) : Transport.Dom (X.self.all.rich H) a b := ⟨x, y⟩
  exact both (convex_of (convex_plus rest (b := L • term n R.U.ν + (drift.1 n - term n (tiny R.U.row))) small.1) (by push_cast; module))
    (convex_of (convex_plus (convex_plus rest (convex_plus (cv g) (cv g))) (b := L • term n R.U.ν - (drift.1 n - term n (tiny R.U.row))) small.2) (by push_cast; module))

end FormsAsCovers.Summit.Prime.Interior.Sited
