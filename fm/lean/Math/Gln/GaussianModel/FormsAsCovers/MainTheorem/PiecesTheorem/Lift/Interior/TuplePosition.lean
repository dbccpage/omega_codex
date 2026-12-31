import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.GenericHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TestHypotheses
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.TotalLength

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Prime.Interior
open CategoryTheory GaussianFoundations.Laurent QuaternionForms Filter Finset Model Model.Over
open Grand.Limit (Divisors)
open Products (GradedSubmodules Shifted)
open Products.Rough (ex dm HasLengths ex_eq dim_map_eq_sub_dim_inf_ker dim_submodule_mono convex_of convex_add convex_smul convex_nsmul)
open Transport (IsAmple)

variable {P ι : Type} [Divisors P] {d : ℕ} {X : Summit.Model P d} {Y : X.Over} {H : (convex P).Convex} {M : Y.Mod H} {a b c e o : Deg H} {s t : Y.Ring}

local notation "𝐡" => Tests.Space.polar H
local notation "Cvx" => Grand.Limit.IsConvex

open FormsAsCovers.Summit.Products.Lat (Stage grid)
open FormsAsCovers.Summit.Products.Steps (tick)
open scoped NNRat

variable [NeZero d] {F : Products.Lat.Frame ι X H} {W E : Stage F} {S : Products.Generic.Site W} {q N k T A M u : ℕ} {p₂ : Products.Lat.Point} {m δ₁ δ₂ θ₁ θ₂ : ℝ} {D₁ D₂ : Deg H}
  {z₁ z₂ : ι → Deg H} (B : Box S q N (grid u 1 0 0) p₂ m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂) (π : Term.TestConstants d F.r₁)

variable (k T A M) in
structure Box.Fit where
  ν : twists F
  (s y b : ℕ)
  wide : IsWide ν
  round (n : ι) : Cvx (F.one.deg n + D₁).1 ∧ Cvx (F.two.deg n + D₂).1
  pos : 0 < y ∧ 0 < k ∧ 0 < u
  mesh : π.q * (k * T) = q * 2 ^ π.Δ.i ∧ s * u = B.s * π.q
  room : M ≤ A ∧ (A + M) * (k * T) < q ∧ M * (y + y) ≤ b ∧ b + M * (y + y) + 1 < q

namespace Box.Fit
variable {B π} (f : B.Fit k T A M π)

def half : rows F := ⟨(grid q 0 f.y 0, 0, (f.y / (2 * q) : ℝ) • D₂), fun p => mul_nonneg (by positivity) (B.pos.2.2.2 p), fun n =>
  convex_of (convex_smul (t := f.y / (2 * q)) (f.round n).2 (by positivity)) (by simp [degree, grid, F.deg_by, Products.Lat.Frame.dir])⟩

def layout : B.Layout k T A M where
  ν := 2 ^ π.Δ.i • f.ν
  ξ := (A * 2 ^ π.Δ.i + f.s) • k • f.ν
  top := π.q • k • f.ν
  e := ⟨(grid q 1 0 0, f.ν, (q : ℝ)⁻¹ • D₁), fun p => mul_nonneg (by positivity) (B.pos.2.2.1 p), fun n =>
    convex_of (convex_smul (t := (q : ℝ)⁻¹) (f.round n).1 (by positivity)) (by simp [degree, grid, F.deg_by, Products.Lat.Frame.dir])⟩
  g := flat (grid q 0 f.y 0, f.ν) + f.half
  y := f.y + f.y
  b := f.b
  first := ⟨rfl, le_of_eq (by have : q ≠ 0 := (by have := f.room; omega); simp [twoFactorBound, ← Nat.cast_smul_eq_nsmul ℝ, this])⟩
  second := ⟨⟨add_grid q 0 _ 0 _, fun p => by
    have : q ≠ 0 := (by have := f.room; omega); have : 0 ≤ D₂.1 p := B.pos.2.2.2 p
    rw [map_add, twoFactorBound_flat]; simp [twoFactorBound, half]; field_simp; nlinarith [f.y.cast_nonneg (α := ℝ)]⟩, by simpa [tiny, half, flat] using f.wide, by have := f.pos; omega⟩
  room := f.room

theorem ticks (n) : letI 𝔥 := F.deg (tick .one π.q 1) n + term n (k • f.ν)
    2 ^ π.Δ.i • 𝔥 = k • value n f.layout.v ∧ (A * 2 ^ π.Δ.i + f.s) • 𝔥 = value n f.layout.base ∧ π.q • 𝔥 = value n (flat (grid q q 0 0, f.layout.top)) := by
  obtain ⟨_, _, _⟩ : q ≠ 0 ∧ π.q ≠ 0 ∧ u ≠ 0 := by have := f.room; have := π.fine; have := f.pos; omega
  have a := congr(($(f.mesh.1) : ℝ)); have b := congr(($(f.mesh.2) : ℝ)); push_cast at a b
  simp only [value_flat, layout, map_add, map_nsmul]; simp only [degree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, grid, tick, F.deg_add, F.deg_by]; push_cast
  have := f.pos.2.1
  simp only [← Nat.cast_smul_eq_nsmul ℝ]; push_cast
  rw [show (T : ℝ) = q * 2 ^ π.Δ.i / (π.q * k) by rw [← a]; field_simp, show (f.s : ℝ) = B.s * π.q / u by rw [← b]; field_simp]
  refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> field_simp <;> ring

variable {𝒬 : Term.Query E} (x : 𝒬.Spot) {b j : ℕ} (a : ℕ)

def place (count : 0 < π.count) (early : π.Δ.A ≤ a) (short : f.s ≤ 2 ^ π.Δ.i) (near : π.drift * π.k * π.Λ * (f.s / π.q) ≤ π.α) (η0 : 0 ≤ 𝒬.M.η) (mesh : π.q ∣ 𝒬.M.q')
    (room : (d + 3) * (a + π.count + π.Δ.A + 2) * 2 ^ π.Δ.i ≤ π.q ∧ F.r₁ < 2 ^ π.Δ.i ∧ (d + 2) * b + F.r₂ + 1 < 𝒬.M.q') (far : π.q ≤ j * 2 ^ π.Δ.i ∧ 𝒬.M.q' ≤ j * b)
    (large : π.Λ = 4 * (d + 1) ^ (d * j + 2)) (small : (d + 2) * (F.r₁ + F.r₂ + 2) ^ 𝒬.M.q' * 𝒬.M.η ≤ 1 / 4) {β : ι → ℕ}
    (late : Tendsto β F.𝒰 atTop) (side : Term.Side E 𝒬.M.q') (later : π.Offset) : x.Place π :=
  have fits (i : Fin π.count) : (i + 1 + a) * 2 ^ π.Δ.i + f.s + (π.Δ.A ⊔ (d + 1)) * 2 ^ π.Δ.i ≤ π.q := by
    grw [← room.1, short, ← add_one_mul, ← add_mul, max_le_add_of_nonneg zero_le zero_le]; gcongr ?_ * _; nlinarith [i.2]
  { b := ⟨b, by nlinarith [room.2.2]⟩
    start i := (i + 1 + a) * 2 ^ π.Δ.i + f.s
    fits i := ⟨le_add_right (by gcongr; omega), fits i⟩
    total := by
      obtain ⟨t, e⟩ := mesh
      have t0 : 0 < t := pos_of_mul_pos_right (e ▸ zero_le.trans_lt room.2.2) zero_le
      rw [large]
      refine Term.Windows.total_mem (k := t) (ω := ⟨π.count, π.q, 2 ^ π.Δ.i, fun i => (i + 1 + a) * 2 ^ π.Δ.i + f.s⟩)
        (smooth := x.smooth) (slow := x.given.2.1) (inside := by nlinarith only [room.2.2])
        (formula := Term.formula_row (r := x.r.copy ((𝒬.ready.copy.pow 𝒬.ν').pow 𝒬.ν)) x.given.1 x.given.2.2.2 _) (m0 := x.pos) (η0 := η0) (mesh := by rw [e, mul_comm]) (le := fun
          | (U, .inl i) => le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (le_sup_of_le_right (card_finset_fin_le U))) _) (fits i)
          | (_, .inr b) => by cases b <;> simp [Term.Windows.level, Term.Windows.first, Term.Windows.stride])
        (r := (∅, .inl ⟨0, count⟩)) (far := ⟨far.1.trans (by simp [Term.Windows.level, Term.Windows.first]; gcongr; exact le_add_right (Nat.le_mul_of_pos_left _ (by omega))), far.2⟩) (room := ⟨?_, room.2.2⟩) (tiny := small)
      have : (d + 2) * ((1 + a) * 2 ^ π.Δ.i + f.s) + F.r₁ < π.q := by
        grw [short, ← room.1]; exact (Nat.add_lt_add_left room.2.1 _).trans_le (by rw [← add_one_mul, ← mul_assoc, ← add_one_mul]; gcongr ?_ * _; nlinarith)
      simp [Term.Windows.level, Term.Windows.first, e]; nlinarith
    side, later
    offset := f.s / π.q
    near := ⟨div_le_one_of_le₀ (mod_cast by have := fits ⟨0, count⟩; omega) zero_le, by simpa using near⟩
    e := (k • f.ν).1
    tiny := (k • f.ν).2
    ample n := let ⟨δ, p, c⟩ := (f.wide n).smul (Nat.cast_pos.2 f.pos.2.1); ⟨δ, p, by rwa [Nat.cast_smul_eq_nsmul] at c⟩
    β
    large := late }

end Box.Fit
end FormsAsCovers.Summit.Prime.Interior
