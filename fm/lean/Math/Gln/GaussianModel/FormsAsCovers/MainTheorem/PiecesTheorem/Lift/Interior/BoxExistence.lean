import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Lift.Interior.TuplePosition
import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.SmoothStage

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

open Topology
open FormsAsCovers.Summit.Products.Lat (Stage grid)
open scoped NNRat

structure Numbers where
  (N k A M o q₀ T u₁ u₂ : ℕ) (μ₁ μ₂ θ₁ θ₂ : ℝ)

variable [NeZero d] {F : Products.Lat.Frame ι X H} {E : Stage F} {𝒬 : Term.Query E}

abbrev _root_.FormsAsCovers.Summit.Prime.Term.Query.Spot.own (x : 𝒬.Spot) : Products.Generic.Site ((E.pow 𝒬.ν').pow 𝒬.ν) := ⟨𝒬.p, 𝒬.L, Products.Generic.relations x.r 𝒬.s 𝒬.t, x.g⟩

structure Sited (I : Numbers) (π : Term.TestConstants d F.r₁) (D₁ D₂ : Deg H) (z₁ z₂ : ι → Deg H) (β : ι → ℕ) (x : 𝒬.Spot) where
  B : Box x.own (I.q₀ * (I.k * I.T)) I.N (grid I.u₁ 1 0 0) (grid I.u₂ 0 1 0) x.m (I.μ₁ * x.m) (I.μ₂ * x.m) I.θ₁ I.θ₂ D₁ D₂ z₁ z₂
  f : B.Fit I.k I.T I.A I.M π
  κ : twists F
  twist : f.ν = B.ν₁ + B.ν₂ + κ ∧ ∀ n, Cvx (I.θ₂ • term n f.ν - term n (B.ν₁ + B.ν₂)).1
  steps : f.y = I.k * I.T ∧ f.b = 2 * I.M * (I.k * I.T) ∧ (f.s / π.q : ℝ) ≤ I.θ₁
  place : x.Place π
  corner : grid 𝒬.M.q' 0 place.b 0 = B.corner f.b ∧ ∀ k, grid 𝒬.M.q' 0 (place.side.row k) 0 = B.corner (f.b + (k + I.o) * (f.y + f.y))
  same : place.start = (fun i => (i.1 + 1 + (I.A - I.M)) * 2 ^ π.Δ.i + f.s) ∧ place.e = (I.k • f.ν).1 ∧ place.β = β ∧ place.offset = f.s / π.q ∧ place.side.σ = B.τ
  later : place.later.1 = f.s / π.q + (I.k + (d + 1) : ℕ) / (I.q₀ * (I.k * I.T) : ℕ)

theorem Sited.window {I π D₁ D₂ z₁ z₂ β} {x : 𝒬.Spot} (Z : Sited I π D₁ D₂ z₁ z₂ β x) {j : ℕ} (l : I.A < j + I.M ∧ j + I.M ≤ I.A + π.count) : ∃ i, Z.place.start i = j * 2 ^ π.Δ.i + Z.f.s :=
  have := Z.f.room.1; ⟨⟨j + I.M - I.A - 1, by omega⟩, by rw [Z.same.1]; dsimp only; congr 2; omega⟩

set_option maxHeartbeats 1600000 in
theorem exists_sited (d : ℕ) [NeZero d] : ∃ N : ℕ, ∀ k > 0, ∀ count > 0, ∀ o, ∀ M > d + o, ∀ A ≥ M, ∀ᶠ q₀ : ℕ in atTop, ∀ T > (0 : ℕ), ∀ μ₁ > (0 : ℝ), ∀ᶠ θ₁ in 𝓝[>] (0 : ℝ), ∃ u₁ > 0, ∀ r₁, ∀ᶠ i in atTop,
    ∀ᶠ μ₂ in 𝓝[>] (0 : ℝ), ∀ᶠ θ₂ in 𝓝[>] (0 : ℝ), ∃ u₂ > 0, ∀ r₂, ∃ u > 0, ∀ q' > 0, u ∣ q' → ∀ᶠ η in 𝓝[>] (0 : ℝ),
    ∀ {P ι : Type} [Divisors P] {X : Summit.Model P d} {H} {F : Products.Lat.Frame ι X H} {E : Stage F} {𝒬 : Term.Query E} {π : Term.TestConstants d F.r₁} {D₁ D₂ z₁ z₂ β} {ν : twists F},
      F.r₁ = r₁ ∧ F.r₂ = r₂ ∧ 𝒬.M.q' = q' ∧ 𝒬.M.η = η ∧ π.Δ.i = i ∧ π.count = count → π.q = q₀ * 2 ^ i ∧ π.Δ.A ≤ A - M ∧ π.Λ = 4 * (d + 1) ^ (d * q₀ + 2) ∧ π.q ∣ q' →
      |π.drift| * ((π.k + π.sides) * π.Λ * (θ₁ + (d + 2) / T)) ≤ π.α ∧ θ₁ + (d + 2) / T ≤ 1 →
      Side F (grid u₁ 1 0 0) D₁ z₁ → Side F (grid u₂ 0 1 0) D₂ z₂ → (∀ n, Cvx (F.one.deg n + D₁).1 ∧ Cvx (F.two.deg n + D₂).1) → IsWide ν →
      Tendsto β F.𝒰 atTop → ∀ x : 𝒬.Spot, ∃ (Z : Sited ⟨N, k, A, M, o, q₀, T, u₁, u₂, μ₁, μ₂, θ₁, θ₂⟩ π D₁ D₂ z₁ z₂ β x) (κ : _), Z.f.ν = κ + ν := by
  refine (exists_box d).imp fun N box k k0 count c0 o M M0 A early => (eventually_ge_atTop ((d + 3) * (4 * A + count + 4))).mono fun q₀ big T T0 μ₁ pos => ?_
  obtain ⟨e, e0, he⟩ : ∃ e > 0, k * T = e := ⟨_, by positivity, rfl⟩
  have room : 3 * (4 * A + count + 4) ≤ q₀ := le_trans (by gcongr; omega) big
  have q0 : 0 < q₀ := by omega
  filter_upwards [box (q₀ * (k * T)) (by nlinarith only [room, he, e0]) μ₁ pos, Ioc_mem_nhdsGT one_pos] with θ₁ box ⟨p₁, l₁⟩
  obtain ⟨a, box⟩ := ((tendsto_atTop_mono (fun a => Nat.le_mul_of_pos_left (2 ^ a) q0) (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually box).exists
  refine ⟨q₀ * 2 ^ a, by positivity, fun r₁ => (eventually_ge_atTop (a + r₁)).mono fun i late => box.mono fun μ₂ box => ?_⟩
  filter_upwards [box, Ioc_mem_nhdsGT one_pos] with θ₂ box ⟨p₂, l₂⟩
  refine ((eventually_gt_atTop 0).and box).exists.imp fun u₂ ⟨u0, box⟩ => ⟨u0, fun r₂ => ?_⟩
  obtain ⟨u, pos, box⟩ := box (r₁ ⊔ r₂)
  refine ⟨q₀ * (k * T) * (q₀ * 2 ^ a) * u₂ * u * (r₂ + 2), by positivity, fun q' q1 dvd => ?_⟩
  filter_upwards [box, self_mem_nhdsWithin, nhdsWithin_le_nhds (((continuous_const_mul ((d + 2) * (r₁ + r₂ + 2) ^ q' : ℝ)).tendsto 0).eventually_le_const (u := 1 / 4) (by simp))]
  rintro η box (η0 : 0 < η) small P ι _ X H F E 𝒬 π D₁ D₂ z₁ z₂ β ν ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ ⟨mesh, margin, large, divides⟩ drift one two round wide top x
  obtain ⟨B⟩ := box (S := x.own) (Term.isSmooth_of_copy (𝒬.ready.follows 𝒬.ν 𝒬.ν' x.r 𝒬.s 𝒬.t) x.smooth) 
    (isSoft (S := x.own) (fun _ => 𝒬.ready.taut_pow ..) rfl x.given.1 x.given.2.2.1 x.given.2.2.2) x.pos rfl q1 (dvd_of_mul_right_dvd dvd) le_rfl one two
  obtain ⟨v, fine, eq⟩ : ∃ v ≥ F.r₂ + 2, 𝒬.M.q' = q₀ * (k * T) * (u₂ * v) := by
    obtain ⟨w, eq⟩ := dvd
    have := pos_of_mul_pos_right (eq ▸ q1) zero_le
    exact ⟨q₀ * 2 ^ a * u * w * (F.r₂ + 2), Nat.le_mul_of_pos_left _ (by positivity), by rw [eq]; ring⟩
  have v0 : 0 < v := by omega
  have first : (B.s * e : ℝ) ≤ θ₁ * 2 ^ a := by have := (B.small .one).1; simp [grid] at this; rw [← he]; push_cast; field_simp at this; linarith only [this]
  have second : B.t * (q₀ * (k * T)) ≤ u₂ := by
    have := (B.small .two).2; grw [l₂] at this; simp [grid] at this; field_simp at this; rw [← Nat.cast_le (α := ℝ)]; push_cast; linarith only [this]
  have row (y t : ℕ) : grid 𝒬.M.q' 0 (y * (u₂ * v) + t * (q₀ * (k * T)) * v) 0 = grid (q₀ * (k * T)) 0 y 0 + t • grid u₂ 0 1 0 := by
    rw [grid_mul (mul_pos u0 v0) (q₀ * _), grid_mul (u := q₀ * (k * T) * v) (by positivity) u₂, mul_left_comm u₂, ← eq, smul_grid, add_grid]; simp [mul_assoc]
  have inside {y} (l : y ≤ 4 * M * e) : (d + 2) * (y * (u₂ * v) + B.t * (q₀ * (k * T)) * v) + F.r₂ + 1 < 𝒬.M.q' := by
    have unit : F.r₂ + 1 < u₂ * v := by nlinarith only [fine, u0]
    grw [second, add_assoc, eq, he]; refine (Nat.add_lt_add_left unit _).trans_le ?_
    rw [← add_one_mul, ← mul_assoc, ← add_one_mul]; gcongr ?_ * _; grw [l, ← big, ← early]; nlinarith only [e0, Nat.zero_le (d * π.count * e), Nat.zero_le (M * e), Nat.zero_le (π.count * e)]
  obtain ⟨j, hj⟩ := exists_add_of_le (le_self_add.trans late)
  have less : (B.s : ℝ) ≤ θ₁ * 2 ^ a := (le_mul_of_one_le_right (by simp) (Nat.one_le_cast.2 e0)).trans first
  have offset : ((B.s * 2 ^ j : ℕ) / π.q : ℝ) ≤ θ₁ := by
    rw [mesh, hj, div_le_iff₀ (by positivity)]; push_cast; grw [less, ← Nat.one_le_cast.2 q0]; exact le_of_eq (by ring)
  let f : B.Fit k T A M π := ⟨B.ν₁ + B.ν₂ + (⌈θ₂⁻¹⌉₊ • (B.ν₁ + B.ν₂) + ν), B.s * 2 ^ j, k * T, 2 * M * (k * T),
    fun n => by rw [← add_assoc, add_comm]; exact (wide n).add (convex_term n (B.ν₁ + B.ν₂ + ⌈θ₂⁻¹⌉₊ • (B.ν₁ + B.ν₂))), round, ⟨by positivity, k0, by positivity⟩, by rw [mesh, hj]; constructor <;> ring,
    early, by rw [he]; gcongr; omega, by linarith only, by rw [he]; nlinarith only [room, e0, early]⟩
  obtain ⟨_, _, -⟩ := π.pos
  have near {y c : ℝ} (z : 0 ≤ y) (l : y ≤ θ₁ + (d + 2) / T) (p : 0 ≤ c) (o : c ≤ π.k + π.sides) : π.drift * (c * π.Λ * y) ≤ π.α := by grw [← drift.1, ← l, ← o, ← le_abs_self]
  have later : ((f.s / π.q + (k + (d + 1) : ℕ) / (q₀ * (k * T) : ℕ) : ℚ≥0) : ℝ) ≤ θ₁ + (d + 2) / T := by
    simp only [NNRat.cast_add, NNRat.cast_div, NNRat.cast_natCast]
    exact add_le_add offset ((div_le_div_iff₀ (by positivity) (by positivity)).2 (mod_cast by grw [← Nat.le_mul_of_pos_left (k * T) q0, ← mul_assoc]; gcongr; nlinarith only [k0]))
  refine ⟨⟨B, f, _, ⟨rfl, fun n => convex_add (convex_smul (convex_term n (B.ν₁ + B.ν₂ + ν)) p₂.le)
      (convex_smul (convex_term n (B.ν₁ + B.ν₂)) (sub_nonneg.2 ((inv_le_iff_one_le_mul₀' p₂).1 (Nat.le_ceil _)))) (by simp only [f, map_add, map_nsmul]; module)⟩, ⟨rfl, rfl, offset⟩,
    f.place x (A - M) (j := q₀) c0 margin ?_ (by simpa only [mul_assoc] using near (c := π.k) (by positivity) (le_add_of_le_of_nonneg offset (by positivity)) π.pos.1.le (by simp)) η0.le divides
      ⟨by rw [mesh]; grw [← big]; gcongr _ * ?_ * _; omega, (le_add_self.trans late).trans_lt Nat.lt_two_pow_self, inside (y := f.b) (by simp only [f, he]; gcongr; norm_num)⟩
      ⟨mesh.le, ?_⟩ large small top ⟨B.τ, 0 * (u₂ * v) + B.l * (q₀ * (k * T)) * v, ?_, fun n => (f.b + (n + o) * (f.y + f.y)) * (u₂ * v) + B.t * (q₀ * (k * T)) * v, fun n => ?_⟩
      ⟨_, NNRat.cast_le.1 ((later.trans drift.2).trans_eq NNRat.cast_one.symm), near (NNRat.cast_nonneg _) later (by positivity) le_rfl⟩,
    ⟨row .., fun _ => row ..⟩, ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, _, (add_assoc ..).symm⟩
  · rw [hj, pow_add]; exact Nat.mul_le_mul_right _ (mod_cast less.trans (mul_le_of_le_one_left (by positivity) l₁))
  · rw [eq, mul_assoc]; gcongr _ * ?_; exact le_add_right (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega)))
  · rw [row]; exact B.ν₂.2.1.congr fun n => by rw [Pi.sub_apply, (B.deg n).2, show grid _ 0 0 0 = 0 by simp [grid], zero_add]; exact add_sub_cancel_left ..
  have := inside (y := f.b + (n + o) * (f.y + f.y)) (by simp only [f, he]; nlinarith only [n.is_le, M0])
  grw [B.le.2]; nlinarith only [this, Nat.zero_le ((f.b + (n + o) * (f.y + f.y)) * (u₂ * v)), Nat.zero_le (B.t * (q₀ * (k * T)) * v)]

end FormsAsCovers.Summit.Prime.Interior
