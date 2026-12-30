import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.BoxLabels
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Faces.BoxRows

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Interior
open Filter
open FormsAsCovers.Summit.Products.Lat (grid)
open FormsAsCovers.Summit.Fibres.Finer.FibreRefinement (DensityRay faceCount)
open FormsAsCovers.Summit.Strong (Course smalls rowCount)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P ι τ : Type} [Grand.Limit.Divisors P] {d : ℕ} [NeZero d] (X : Summit.Model P d) (N : ℕ)

irreducible_def middle (d : ℕ) : ℕ := (exists_middle d).choose
irreducible_def uses : ℕ × ℕ × ℕ × ℝ := (exists_labels X N (middle d)).choose

def boxRowCount : ℕ := (uses X N).1
def boxShift : ℕ := (uses X N).2.1
irreducible_def boxRowBound : ℕ := (uses X N).2.2.1 + (boxRowCount X N + (2 * d + 2) + rowCount d)
def boxConstCost : ℝ := (uses X N).2.2.2

theorem uses_spec : (middle d ≤ boxRowCount X N ∧ 0 ≤ boxConstCost X N) ∧ HasLabels X N (boxRowCount X N) (boxShift X N) (uses X N).2.2.1 (boxConstCost X N) := by
  rw [boxConstCost, boxRowCount, boxShift, uses_def]; exact (exists_labels X N _).choose_spec

variable {X N} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {W W' : Products.Lat.Stage F} {S : Products.Generic.Site W} {q u₁ u₂ : ℕ} {m δ₁ δ₂ θ₁ θ₂ : ℝ} {D₁ D₂ : Deg H}
  {z₁ z₂ : ι → Deg H} (B : Box S q N (grid u₁ 1 0 0) (grid u₂ 0 1 0) m δ₁ δ₂ θ₁ θ₂ D₁ D₂ z₁ z₂)

theorem convex_plus {a b : Deg H} (x : Cvx a.1) (y : Cvx b.1) : Cvx (a + b).1 := x.add y

omit [NeZero d] in
theorem negligible_add {Z u v : P → ℝ} (x : X.Negligible Z u) (y : X.Negligible Z v) : X.Negligible Z (u + v) := fun _ big =>
  ((tendsto_id.atTop_div_const two_pos).eventually ((x (big.smul one_half_pos)).and (y (big.smul one_half_pos)))).mono fun _ k => (k.1.add k.2).mono fun _ => le_of_eq (by dsimp; ring)

omit [NeZero d] in
theorem negligible_nsmul {Z u : P → ℝ} (x : X.Negligible Z u) (pos : 0 ≤ u) : ∀ k : ℕ, X.Negligible Z (k • u)
  | 0 => fun _ big => (x big).mono fun _ k => k.mono (sub_le_sub_left ((zero_smul ..).trans_le pos) _)
  | k + 1 => succ_nsmul u k ▸ negligible_add (negligible_nsmul x pos k) x

variable (F) in
def IsConvexUpToNegligible (b : Deg H) (p : Products.Lat.Point) (z : Deg H) (n : ι) : Prop := ∃ v : Deg H, 0 ≤ v.1 ∧ X.Negligible b v ∧ Cvx (F.deg p n - (z - v)).1

structure Box.Use where
  (i e f : Bool) (w : rows F) (j a b x y u v : ℕ) (ν κ : twists F)
  plain : tiny w = 0
  side : e → i
  has : B.Has i w u v
  high : 0 < b ∧ (!e).toNat ≤ y
  wide : IsWide ν
  small (n : ι) : Cvx (θ₂ • term n ν - term n (B.ν₁ + B.ν₂)).1
  column : cond f (0 < a ∧ i.toNat ≤ x) (i = false ∧ a = 0 ∧ j = 0)
  room : letI M := boxRowBound X N; M * (x + u) ≤ a ∧ B.Allows i j (a + M * (x + u)) ∧ M * (y + v) ≤ b ∧ b + M * (y + v) + 1 < q

omit [NeZero d] in
variable {B} in
theorem Box.Allows.below {i j x y} (h : B.Allows i j y) (le : x ≤ y) : B.Allows i j x := Or.imp (.imp_left le.trans_lt) (.imp_right (.imp_left le.trans)) h

namespace Box.Use
variable {B} (U : B.Use)

abbrev step : rows F := flat (grid q U.x U.y 0, U.ν)

abbrev row : rows F := flat (grid q U.a U.b 0 + (U.j • grid u₁ 1 0 0 + B.t • grid u₂ 0 1 0), B.ν₁ + B.ν₂ + (U.κ + N • U.ν) + boxShift X N • U.ν) + boxRowCount X N • (U.step + U.w)

def rest (b : ℕ) : rows F := flat (grid q U.a (U.b - b) 0, B.ν₁ + B.ν₂ + (U.κ + N • U.ν) + boxShift X N • U.ν) + boxRowCount X N • (U.step + U.w) + flat (U.j • grid u₁ 1 0 0, 0)

theorem value_rest {b} (le : b ≤ U.b) (n) : value n (U.rest b) = value n U.row - degree F n (B.corner b) := by
  have e : grid q U.a U.b 0 = grid q U.a (U.b - b) 0 + grid q 0 b 0 := by rw [add_grid, Nat.sub_add_cancel le, add_zero]
  simp only [rest, map_add, map_nsmul, value_flat, e, map_zero]; abel

abbrev edge : ι → Deg H := cond U.e (B.k • z₁) (cond U.i (B.k • z₁ + B.l • z₂) (B.l • z₂))

def after (r l : ℕ) : Products.Lat.Point :=
  grid q (U.a + (r * (U.x + U.u) + l * U.x)) (U.b + (r * (U.y + U.v) + l * U.y)) 0 + (U.j • grid u₁ 1 0 0 + B.t • grid u₂ 0 1 0)

theorem after_eq (r l : ℕ) : U.after r l = grid q U.a U.b 0 + (U.j • grid u₁ 1 0 0 + B.t • grid u₂ 0 1 0) + r • point (U.step + U.w) + l • point U.step := by
  simp only [after, map_add, U.has.1, point_flat, add_grid, smul_grid]; rw [add_assoc, add_grid, add_right_comm (grid q U.a U.b 0), add_grid]

theorem allows {r l : ℕ} (le : r + l ≤ boxRowBound X N) : B.Allows U.i U.j (U.a + (r * (U.x + U.u) + l * U.x)) ∧ U.b + (r * (U.y + U.v) + l * U.y) + 1 < q := by
  have key (x u : ℕ) : r * (x + u) + l * x ≤ boxRowBound X N * (x + u) := by grw [← le, add_mul r l]; gcongr; exact le_self_add
  exact ⟨U.room.2.1.below (Nat.add_le_add_left (key ..) _), by grw [key]; exact U.room.2.2.2⟩

abbrev course (S' : Products.Generic.Site W') (Z : W'.Sub) (all : τ → Products.Lat.Point) (label : Products.Lat.Point) (drift : smalls F) (pos : S'.g.Pos ∧ S'.g .slow = 1)
    (mem : ∀ ⦃r l⦄, r + l ≤ boxRowBound X N → Products.Generic.IsFamily S'.L (S'.add (U.after r l)).g (fun _ => Z) ∧ ∃ k, all k = U.after r l) : Course S' Z all :=
  Interior.course U.row U.step U.w label 0 drift pos.1 ⟨pos.2, by simp [U.has.1, grid, Products.Lat.Dir.by]⟩ fun r x l y => by
    rw [show point U.row + r • point (U.step + U.w) + l • point U.step = U.after (boxRowCount X N + r) l by rw [after_eq, map_add, map_nsmul, add_smul, ← add_assoc _ _ (r • _)]; rfl]
    exact mem (by rw [boxRowBound_def]; omega)

theorem spares {b z z' : Deg H} {n} (small : 0 ≤ θ₂ ∧ θ₂ ≤ θ₁ ∧ faceCount X * θ₁ ≤ 1) (first : IsConvexUpToNegligible F b (grid u₁ 1 0 0) (z₁ n) n) (second : IsConvexUpToNegligible F b (grid u₂ 0 1 0) (z₂ n) n) :
    Fibres.Finer.FibreRefinement.Spares X b (F.deg (grid q U.x U.y 0) n + U.ν.1 n) z z' (U.edge n) := by
  obtain ⟨⟨v, v0, vn, vc⟩, w, w0, wn, wc⟩ := And.intro first second
  obtain ⟨k, l, e, x, y⟩ : ∃ k l : ℕ, U.edge n = k • z₁ n + l • z₂ n ∧ k ≤ U.x * B.s ∧ l ≤ U.y * B.t := by
    have x (i : U.i) : B.k ≤ U.x * B.s := B.le.1.trans (Nat.le_mul_of_pos_left _ (by have := U.column; revert this; cases U.f <;> simp [i]; omega))
    have y (e : U.e = false) : B.l ≤ U.y * B.t := B.le.2.trans (Nat.le_mul_of_pos_left _ (by have := U.high.2; rwa [e] at this))
    unfold edge; cases e : U.e
    · cases i : U.i
      exacts [⟨0, _, by simp, zero_le, y e⟩, ⟨_, _, rfl, x i, y e⟩]
    exact ⟨_, 0, by simp, x (U.side e), zero_le⟩
  refine ⟨k • v + l • w, add_nonneg (nsmul_nonneg v0 k) (nsmul_nonneg w0 l), negligible_add (negligible_nsmul vn v0 k) (negligible_nsmul wn w0 l), 0, fun j le => ?_⟩
  have key {k x s : ℕ} {p g : Products.Lat.Point} {θ : ℝ} (l : k ≤ x * s) (one : faceCount X * θ ≤ 1) (h : ∀ i, (s • p) i ≤ θ * g i) : (j * k) • p ≤ x • g := fun i => by
    rw [← NNRat.cast_le (K := ℝ)]; replace h := h i
    simp only [Pi.smul_apply, nsmul_eq_mul, NNRat.cast_mul, NNRat.cast_natCast, Nat.cast_mul] at h ⊢
    grw [le, l, Nat.cast_mul, mul_assoc, mul_assoc, h, mul_left_comm, ← mul_assoc _ θ, one, one_mul]
  obtain ⟨g, sum⟩ := exists_add_of_le (add_le_add (key x small.2.2 (B.small · |>.1)) (key y (by grw [small.2.1, small.2.2]) (B.small · |>.2)))
  rw [smul_grid U.x, smul_grid U.y, add_grid, mul_one, mul_one, mul_zero, mul_zero, add_zero, zero_add] at sum
  have deg : F.deg (grid q U.x U.y 0) n = (j * k) • F.deg (grid u₁ 1 0 0) n + (j * l) • F.deg (grid u₂ 0 1 0) n + F.deg g n := by
    change degree F n _ = _; rw [sum, map_add, map_add, map_nsmul, map_nsmul]; rfl
  have times {a : Deg H} (x : Cvx a.1) (k : ℕ) : Cvx (k • a).1 := (convex P).Convex.nsmul_mem x k
  exact Products.Rough.convex_of (convex_plus (convex_plus (times vc (j * k)) (times wc (j * l))) (convex_plus (F.convex_deg g n) (U.ν.2.2 n).1)) (by rw [deg, e]; module)

set_option maxHeartbeats 800000 in
theorem eventually_labels {S' : Products.Generic.Site W'} {Z} {all : τ → _} {label drift given mem} (pos : S.g.Pos) (small : 0 < θ₂ ∧ θ₂ ≤ θ₁ ∧ θ₁ ≤ 1 / 2) :
    letI R := U.course S' Z all label drift given mem; letI ρ := 1 * cond U.e B.τ 1; letI σ := cond U.e B.ρ (B.σ U.i)
    ∀ᶠ n in F.𝒰, ∀ (V : View S n) (_ : Face V.o (V.odd.ker (ρ n)) V.Z) (_ : Face V.o (V.odd.ker (ρ n * σ n)) V.Z) (_ : Face V.o (V.odd.rest (ρ n) (σ n)) V.Z)
      {o c : Deg H} (J₀ : Face o (V.odd.ker (ρ n)) V.Z) (J : Face o (V.odd.ker (ρ n * σ n)) V.Z) {k : ℕ} {z z' 𝒱 θ t}
      {ω : DensityRay X 𝒱 (value n (U.step + U.w)) z z' θ t} {T : Ends.Wide (W.Y n) H} {K sites} {s γ y δ : ℝ}, Model.Over.IsPlain V.M → V.o + c = k • V.T.deg 1 + o →
      Cvx (value n U.row - c).1 →      ω.Gives (V := T) K s (R.step n) (value n U.w) o (R.start n - c) (R.stride n) (U.edge n) γ y δ →
      Summit.Strong.Copies (V := T) (V' := J₀.L.wide) K (fun _ => ⊥) sites s → V.Labels J ω (value n U.row - c) (max γ (boxConstCost X N * (cond U.i δ₁ δ₂ * V.w))) y δ := by
  have le (x : ℕ) := Nat.mul_le_mul_right x (le_self_add.trans (boxRowBound_def X N).ge)
  have labels := (uses_spec X N).2
  exact labels (U.course S' Z all label drift given mem) (B := B) (j := U.j) (a := U.a) (b := U.b) (x := U.x) (y := U.y) (ν := U.ν) (κ := U.κ + N • U.ν)
    U.plain ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl⟩ U.side pos U.has U.high U.wide small U.small U.column ((le _).trans U.room.1)
    (U.room.2.1.below (Nat.add_le_add_left (le _) _)) ((le _).trans U.room.2.2.1) (by grw [le]; exact U.room.2.2.2)

end Box.Use
end FormsAsCovers.Summit.Prime.Interior
