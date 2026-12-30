import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.SingleCase
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.BoxExistence

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior
open Filter
open FormsAsCovers.Summit.Products.Lat (grid)
open FormsAsCovers.Summit.Products.Steps (tick)
open FormsAsCovers.Summit.Products.Rough (convex_of)
open FormsAsCovers.Summit.Products.Generic (IsFamily)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι τ : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] {X : Summit.Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Products.Lat.Stage F}
  {𝒬 : Term.Query E} {I : Numbers} {π : Term.TestConstants d F.r₁} {D₁ D₂ : Deg H} {z₁ z₂ : ι → Deg H} {β : ι → ℕ} {x : 𝒬.Spot} (s : Sited I π D₁ D₂ z₁ z₂ β x)

variable (X I) in
structure Numbers.Suit (c : ℕ) : Prop where
  large : 4 * (boxRowBound X I.N + c) ≤ I.M ∧ d + I.o < I.M
  small : 0 < I.θ₂ ∧ I.θ₂ ≤ I.θ₁ ∧ I.θ₁ ≤ 1 / 2
  spare : Fibres.Finer.FibreRefinement.faceCount X * I.θ₁ ≤ 1

variable (I) in
def Numbers.Divide (q : ℕ) : Prop := 0 < q ∧ I.q₀ * (I.k * I.T) ∣ q ∧ I.u₁ ∣ q ∧ I.u₂ ∣ q

omit [NeZero d] in
theorem rows_above {S : Products.Generic.Site E} {Z : E.Sub} {all : τ → _} {η m : ℝ} {n Q} (r : S.Rounds all (fun _ _ => Z) (η * m) n Q) (le : S.N n ≤ Z n) (k)
    (h : ∀ᶠ i in atTop, Products.xs ⊤ ((S.add (all k)).space S.rel n i) ≤ m * S.unit n i) :
    ∀ᶠ i in atTop, Tests.Mods.row Q (F.deg ((S.add (all k)).far i) n) ≤ (1 + 4 * η) * m * S.unit n i :=
  (r.row_le (k := k) (s := m) (h.mono fun _ => (Products.relLength_mono₂ le_rfl (le _)).trans)).mono fun _ l => l.trans_eq (by ring)

namespace Sited

def bump : rows F := ⟨(point s.f.layout.e, 0, twoFactorBound s.f.layout.e), s.f.layout.e.2⟩

def back (lead : ℕ) : twists F := (I.A + lead) • I.k • s.f.layout.ν

theorem shift_eq : s.B.s • grid I.u₁ 1 0 0 = grid π.q s.f.s 0 0 := by
  rw [smul_grid, grid_mul (show 0 < π.q from Nat.pos_of_mul_pos_right (s.f.mesh.1 ▸ Nat.mul_pos (zero_le.trans_lt s.f.room.2.1) (Nat.two_pow_pos _))) I.u₁,
    grid_mul s.f.pos.2.2 π.q, s.f.mesh.2]; simp [mul_comm]

theorem wide (ν : twists F) : IsWide (ν + s.f.ν) := fun n => (s.f.wide n).imp fun δ => .imp_right fun k =>
  show Cvx (term n (ν + s.f.ν) - δ • Tests.Space.polar H).1 from convex_of (convex_plus (a := term n ν) (b := term n s.f.ν - δ • Tests.Space.polar H) (ν.2.2 n).1 k) (by rw [map_add]; abel)

theorem small (pos : 0 ≤ I.θ₂) (ν : twists F) (n) : Cvx (I.θ₂ • term n (ν + s.f.ν) - term n (s.B.ν₁ + s.B.ν₂)).1 :=
  convex_of (convex_plus (a := I.θ₂ • term n ν) ((ν.2.2 n).1.const_mul pos) (s.twist.2 n)) (by rw [map_add _ ν]; module)

variable {lead : ℕ} (suit : I.Suit X lead)

variable (X I lead) in
def left : ℕ := lead * (I.k * I.T + 1) + I.A * (I.k * I.T) - boxRowCount X I.N * (I.k * I.T + 1)

include s in
theorem rooms {M : ℕ} (lt : boxRowCount X I.N < M) (large : 4 * (M + lead) ≤ I.M) : letI y := I.k * I.T
    (0 < left X I lead ∧ M * (y + 1) ≤ left X I lead ∧ left X I lead + M * (y + 1) < I.q₀ * y ∧ 0 < s.f.b ∧ M * (s.f.y + s.f.y) ≤ s.f.b ∧ s.f.b + M * (s.f.y + s.f.y) + 1 < I.q₀ * y) ∧
      left X I lead + boxRowCount X I.N * (y + 1) = lead * (y + 1) + I.A * y ∧ left X I lead < (2 * I.M + I.A + 1) * y ∧ lead ≤ left X I lead := by
  obtain ⟨a, b, c, e⟩ := s.f.room
  have y0 : 0 < I.k * I.T := s.steps.1 ▸ s.f.pos.1
  have one : 2 * (M * (I.k * I.T + 1) + lead * (I.k * I.T + 1)) ≤ I.M * (I.k * I.T) := by grw [← large]; nlinarith only [y0]
  have three : M * (s.f.y + s.f.y) ≤ I.M * (s.f.y + s.f.y) := Nat.mul_le_mul_right _ (by omega)
  have two := Nat.mul_le_mul_right (I.k * I.T) a
  have := Nat.mul_lt_mul_of_pos_right lt (I.k * I.T).add_one_pos; have := Nat.mul_lt_mul_of_pos_right lt (Nat.add_pos_left s.f.pos.1 s.f.y)
  have := Nat.le_mul_of_pos_right lead (I.k * I.T).add_one_pos
  have : (2 * I.M + I.A + 1) * (I.k * I.T) = 2 * (I.M * (I.k * I.T)) + I.A * (I.k * I.T) + I.k * I.T := by ring
  rw [add_mul] at b; unfold left; omega

theorem row_lt : boxRowCount X I.N < boxRowBound X I.N := by rw [boxRowBound_def]; omega

abbrev second (c : Bool) : s.B.Use := have k := (s.rooms row_lt suit.large.1).1
  { i := false, e := false, f := c, w := s.f.half, j := 0, a := cond c (I.q₀ * (I.k * I.T)) 0, b := s.f.b, x := 0, y := s.f.y, u := 0, v := s.f.y, ν := s.f.ν, κ := s.κ
    plain := rfl, side := id, high := ⟨k.2.2.2.1, s.f.pos.1⟩, wide := s.f.wide, small := s.twist.2
    has := ⟨rfl, fun p => by
      have q0 : (0 : ℝ) < (I.q₀ * (I.k * I.T) : ℕ) := Nat.cast_pos.2 (by omega)
      have : 0 ≤ s.f.y * D₂.1 p := mul_nonneg (by positivity) (s.B.pos.2.2.2 p)
      change (I.q₀ * (I.k * I.T)) • (s.f.y / (2 * (I.q₀ * (I.k * I.T) : ℕ)) * D₂.1 p) ≤ 0 • (0 : ℝ) + s.f.y • D₂.1 p
      simp only [nsmul_eq_mul]; generalize ((I.q₀ * (I.k * I.T) : ℕ) : ℝ) = q at q0; field_simp; linarith only [this]⟩
    column := by cases c; exacts [⟨rfl, rfl, rfl⟩, ⟨zero_le.trans_lt k.2.2.1, le_rfl⟩]
    room := ⟨zero_le, .inr ⟨rfl, by cases c <;> simp, rfl⟩, k.2.2.2.2⟩ }

abbrev first (k : Fin (d + 1)) : s.B.Use := have l := (s.rooms row_lt suit.large.1).1
  { i := true, e := true, f := true, w := s.bump, j := s.B.s, a := left X I lead, b := s.f.b + (k + I.o) * (s.f.y + s.f.y), x := I.k * I.T, y := 0, u := 1, v := 0
    κ := s.κ + s.back lead
    ν := I.k • s.f.layout.ν + s.f.ν, plain := rfl, side := id, has := s.f.layout.first, high := ⟨by omega, le_rfl⟩, wide := s.wide _, small := s.small suit.small.1.le _
    column := ⟨l.1, s.f.pos.1.trans_eq s.steps.1⟩
    room := ⟨l.2.1, .inl ⟨l.2.2.1, rfl⟩, zero_le, by have := suit.large.2; grw [show k + I.o ≤ I.M by omega]; exact s.f.room.2.2.2⟩ }

abbrev double : s.B.Use := have l := (s.rooms row_lt suit.large.1).1
  { i := true, e := false, f := true, w := s.bump + s.f.half, j := s.B.s, a := left X I lead, b := s.f.b, x := I.k * I.T, y := s.f.y, u := 1, v := s.f.y, κ := s.κ + s.back lead
    ν := I.k • s.f.layout.ν + s.f.ν + s.f.ν, plain := (map_add ..).trans (add_zero 0), side := nofun, high := ⟨l.2.2.2.1, s.f.pos.1⟩, wide := s.wide _, small := s.small suit.small.1.le _
    has := by
      simpa only [zero_add] using Box.Has.add (r := s.bump) s.f.layout.first
        (show s.B.Has true s.f.half 0 s.f.y from ⟨rfl, by simpa only [zero_smul] using (s.second suit false).has.2⟩)
    column := ⟨l.1, s.f.pos.1.trans_eq s.steps.1⟩, room := ⟨l.2.1, .inl ⟨l.2.2.1, rfl⟩, l.2.2.2.2⟩ }

theorem steps_eq (c k) : letI L := s.f.layout; (s.second suit c).step + (s.second suit c).w = L.g ∧ (s.first suit k).step + (s.first suit k).w = I.k • L.v + L.e ∧
    (s.double suit).step + (s.double suit).w = I.k • L.v + L.e + L.g := by
  have e : s.f.layout.e = flat (0, s.f.ν) + s.bump := Subtype.ext (Prod.ext (zero_add _).symm (Prod.ext (add_zero _).symm (zero_add _).symm))
  have v : I.k • s.f.layout.v + s.f.layout.e = (s.first suit k).step + s.bump := by
    rw [e, ← add_assoc, Box.Layout.v, ← map_nsmul, ← map_add]; simp only [Prod.smul_mk, Prod.mk_add_mk, smul_grid, mul_zero, add_zero]
  refine ⟨rfl, v.symm, ?_⟩
  rw [v, show s.f.layout.g = flat _ + s.f.half from rfl, add_add_add_comm, ← map_add]; simp only [Prod.mk_add_mk, add_grid, add_zero, zero_add]

variable (U : s.B.Use) {r l : ℕ}
include suit

theorem exists_row {q} (mesh : I.Divide q) (le : r + l ≤ boxRowBound X I.N) : ∃ k : Finset.Iic q × Finset.Iio q, grid q k.1 k.2 0 = U.after r l :=
  have one := suit.small.2.2.trans one_half_lt_one.le; s.B.exists_row mesh.1 mesh.2 ⟨one, suit.small.2.1.trans one⟩ (U.allows le).1 (U.allows le).2

theorem mem_spot (mesh : I.Divide 𝒬.q₂) ⦃r l⦄ (le : r + l ≤ boxRowBound X I.N) : letI S := 𝒬.site x.r x.g
    IsFamily S.L (S.add (U.after r l)).g (fun _ => S.N) ∧ ∃ k : Finset.Iic 𝒬.q₂ × Finset.Iio 𝒬.q₂, grid 𝒬.q₂ k.1 k.2 0 = U.after r l := by
  have := Term.formula_row (r := x.r.copy ((𝒬.ready.copy.pow 𝒬.ν').pow 𝒬.ν)) x.given.1 x.given.2.2.2 (U.after r l) 1 one_pos
  rw [Function.update_eq_self_iff.2 (by simp [x.given.2.1, Box.Use.after, grid, Products.Lat.Dir.by])] at this
  exact ⟨.const this, s.exists_row suit U mesh le⟩

theorem mem_side (k : Fin (d + 1)) (mesh : 0 < 𝒬.M.q ∧ I.q₀ * (I.k * I.T) ∣ 𝒬.M.q ∧ π.q ∣ 𝒬.M.q) (fine : I.Divide 𝒬.M.q') {Z}
    (N : Term.Neutral (𝒬.site x.r (x.g + grid 𝒬.M.q' 0 (s.place.side.row k) 0)) 𝒬.M Z x.m) ⦃r l⦄ (le : r + l ≤ boxRowBound X I.N) : letI S := 𝒬.site x.r x.g
    IsFamily S.L (S.add ((s.first suit k).after r l)).g (fun _ => Z) ∧
      ∃ a : Finset.Iic 𝒬.M.q, grid 𝒬.M.q' 0 (s.place.side.row k) 0 + tick .one 𝒬.M.q a = (s.first suit k).after r l := by
  have finer {u} (k : u ∣ 𝒬.M.q) (a) : ∃ x, grid u a 0 0 = grid 𝒬.M.q x 0 0 := k.elim fun v e =>
    ⟨a * v, by rw [grid_mul (Nat.pos_of_mul_pos_left (e ▸ mesh.1)) u a 0, ← e, zero_mul]⟩
  have split {q u₁ : ℕ} (x : q ∣ 𝒬.M.q) (y : u₁ ∣ 𝒬.M.q) (a b j : ℕ) (p) : ∃ c, grid q 0 b 0 + p + tick .one 𝒬.M.q c = grid q a b 0 + (j • grid u₁ 1 0 0 + p) := by
    obtain ⟨⟨c, e⟩, c', e'⟩ := And.intro (finer x a) (finer y 1)
    refine ⟨c + j * c', ?_⟩
    rw [show grid q a b 0 = grid q 0 b 0 + grid q a 0 0 by simp [add_grid], e, e', show tick .one 𝒬.M.q (c + j * c') = grid 𝒬.M.q c 0 0 + j • grid 𝒬.M.q c' 0 0 by
      rw [smul_grid, add_grid]; simp [grid, Products.Lat.Dir.by]]
    abel
  obtain ⟨a, e⟩ : ∃ a, grid 𝒬.M.q' 0 (s.place.side.row k) 0 + tick .one 𝒬.M.q a = (s.first suit k).after r l := by
    rw [s.corner.2, Box.Use.after, show (s.first suit k).j • grid I.u₁ 1 0 0 = s.f.s • grid π.q 1 0 0 from s.shift_eq.trans (by rw [smul_grid, mul_one, mul_zero])]
    exact split mesh.2.1 mesh.2.2 ..
  obtain ⟨b, row⟩ := s.exists_row suit (s.first suit k) fine le
  have same : (a / 𝒬.M.q : ℚ≥0) = b.1.1 / 𝒬.M.q' := by simpa [grid, Products.Lat.Dir.by] using congrFun (e.trans row.symm) .one
  have inside : a ≤ 𝒬.M.q := Nat.cast_le.1 ((div_le_one₀ (Nat.cast_pos.2 mesh.1)).1 (same.trans_le (div_le_one_of_le₀ (Nat.cast_le.2 (Finset.mem_Iic.1 b.1.2)) zero_le)))
  obtain ⟨_, _, model⟩ := N.model
  refine ⟨?_, ⟨a, Finset.mem_Iic.2 inside⟩, e⟩
  change IsFamily _ (x.g + _) _; rw [← e, ← add_assoc]; exact model.family a inside

theorem eventually_sizes (fine : I.Divide 𝒬.M.q') {Z} {all : τ → _} (le : (𝒬.site x.r x.g).N ≤ Z) (mem : ∀ ⦃r l⦄, r + l ≤ boxRowBound X I.N → ∃ k, all k = U.after r l) :
    letI S := 𝒬.site x.r x.g; ∀ᶠ n in F.𝒰, ∀ ⦃η Q⦄, S.Rounds all (fun _ _ => Z) (η * x.m) n Q →
      ∀ l ≤ d, ∀ᶠ i in atTop, Tests.Mods.row Q (F.deg ((S.add (U.after 0 0 + l • grid (I.q₀ * (I.k * I.T)) U.x U.y 0)).far i) n) ≤ (1 + 4 * η) * x.m * S.unit n i := by
  have inside {l} (le : l ≤ d) : 0 + l ≤ boxRowBound X I.N := by rw [boxRowBound_def]; omega
  have small (l) (o : l ∈ Finset.Iic d) : (𝒬.site x.r x.g).GenericLengthLe (fun n i => Products.xs ⊤ (((𝒬.site x.r x.g).add (U.after 0 l)).space (𝒬.site x.r x.g).rel n i)) x.m := by
    obtain ⟨k, e⟩ := s.exists_row suit U fine (inside (Finset.mem_Iic.1 o))
    rw [← e]; exact x.smooth.size _ (Finset.mem_Iic.1 k.1.2) _ (Finset.mem_Iio.1 k.2.2)
  refine ((eventually_all_finset _).2 small).mono fun n small η Q rounds l o => ?_
  rw [show U.after 0 0 + l • grid _ U.x U.y 0 = U.after 0 l by simp only [U.after_eq, zero_smul, add_zero, point_flat]]
  obtain ⟨k, e⟩ := mem (inside o)
  replace small := small l (Finset.mem_Iic.2 o); rw [← e] at small ⊢
  exact rows_above rounds (le n) k small

end Sited
end FormsAsCovers.Summit.Prime.Interior
