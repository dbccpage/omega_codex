import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.LimitSubmodules.Main

noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace FormsAsCovers.Summit.Prime.Ends.Ready
open QuaternionForms hiding len img
open GaussianFoundations GaussianFoundations.Laurent Grand Grand.Variety Filter Topology Model Model.Over
open Grand.Limit (Divisors)
open Products.Lat (Stage Mult Dir Margins)
open Products.Steps (tick)
open Yoneda (NearSectionPair Sites Scaled)

variable {P ι ρ : Type} [Divisors P] [Fintype ρ] [DecidableEq ρ] {d q : ℕ} [NeZero d] {X : Model P d} {H : (convex P).Convex} {F : Products.Lat.Frame ι X H} {E : Stage F} {m r : ℝ}
  {h : Ready E} {ν ν' : Mult ι} (Δ : StepScaleParameters d (F.r₁ + 1)) {N₀ : ((E.pow ν').pow ν).Sub} {S : Products.Generic.Site ((h.stage.pow ν').pow ν)} (M : Margins) {l : ρ → ℕ} {β : ι → ℕ} {e 𝔥 : ι → Deg H}

set_option maxHeartbeats 800000 in
theorem eventually_settled (side) (follows : h.Follows ν ν' N₀ S.N) (slow : S.g .slow = 1) (formula : ∀ δ > 0, ((h.stage.pow ν').pow ν).plain.Formula (Function.update S.g .slow δ) S.N)
    (deg : ∀ n, 𝔥 n = F.deg (tick .one q 1) n + e n) (tiny : F.Tiny e) (le : ∀ i, l i ≤ q) (large : Tendsto β F.𝒰 atTop) (pos : 0 < r) :
    ∃ k > (0 : ℕ), ∃ α : ι → ℕ, Tendsto (fun n => (k * (β n + 1) : ℕ) / (α n + 1 : ℝ)) F.𝒰 (𝓝 0) ∧
    (∀ᶠ n in F.𝒰, α n + 1 ≤ (β n + 1) ^ 3) ∧ ∀ᶠ n in F.𝒰, ∀ {R : Type} [OpField R] [Consts (E.Y n).C R] [Serves (E.Y n).C R]
      {Ξ : Yoneda.Exchange (E.Y n).C R} {T : NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {Φ : Sites T A} (σ : Scaled (Y := E.Y n) (Products.GradedSubmodules.quot (N₀ n)) Φ (corner F S.g n (T.legs side)) (l · • 𝔥 n)),
      ∀ {Λ : ℝ × ℝ →ₗ[ℝ] Deg H}, (α n + 1 : ℝ) • Λ (1, 0) = F.slow.deg n → (β n + 1 : ℝ) • Λ (0, 1) = F.deg (Dir.fast.by S.L.f) n →
      (∀ a b : ℕ, Λ (a, b) - T.legs side (a, b) ∈ principal (E.Y n) H) → ∃ u > 0,
        σ.w * ((h.stage.pow ν').pow ν).unit n / ((α n + 1) * (β n + 1)) = u ∧
        (∀ x, Nonempty ((h.term ν ν' Δ S M m q n (𝔥 n) x).Twists σ (m * u))) ∧ ∀ i, |Mx.rk (σ.R _ (σ.G.isConvex i)).P - generic S q (l i) * u| ≤ r * u ∧
          letI w := k * (β n + 1); ∀ s ≤ (1 : ℕ), dim σ.Q (l i • 𝔥 n + s • T.deg 1 + corner F S.g n (T.legs side) + T.deg (w, w)) < (2 * r * u + Mx.rk (σ.R _ (σ.G.isConvex i)).P) * w ^ 2 := by
  obtain ⟨k, z, j, far, low⟩ := exists_low slow formula tiny q pos large
  choose α eq using fun n => show ∃ α : ℕ, (α + 1 : ℝ) = k * (β n + 1) * (j n + 1) from mod_cast Nat.exists_add_one_eq.2 (show 0 < k * (β n + 1) * (j n + 1) by positivity)
  refine ⟨k, z, α, ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp far).congr fun n => by rw [eq, Function.comp]; push_cast; field_simp, ?_, ?_⟩
  · filter_upwards [low, large.eventually_ge_atTop k] with n x y
    rw [← Nat.cast_le (α := ℝ)]; push_cast; grw [eq, x.1, y.trans (Nat.le_succ _)]; exact le_of_eq (by push_cast; ring)
  filter_upwards [low.mono fun _ => And.right, eventually_all.2 fun i => le_generic slow formula tiny q (l i) pos] with n low near R _ _ _ Ξ T B A Φ σ Λ x y same
  have := (h.taut_pow ν ν' n).space
  obtain ⟨U, unit⟩ : ∃ U, ((h.stage.pow ν').pow ν).unit n = U := ⟨_, rfl⟩
  have U0 : 0 < U := unit ▸ ((h.stage.pow ν').pow ν).pos n
  have w0 := σ.pos
  obtain ⟨u, val⟩ : ∃ u, σ.w * U / ((α n + 1) * (β n + 1)) = u := ⟨_, rfl⟩
  have tw (m s) : (h.term ν ν' Δ S M m q n (𝔥 n) s).Twists σ (m * u) := by
    convert twists (E := h.term ν ν' Δ S M m q n (𝔥 n) s) σ (m := m * U) side (α n) (β n) (corner_sub S slow x y same) fun i => unit ▸ mul_left_comm .. using 1
    rw [← val]; ring
  refine ⟨u, val ▸ by positivity, by rw [← val, ← unit], (⟨tw m ·⟩), fun i => ?_⟩
  have W := tw 1 0
  have rank : |Mx.rk (σ.R _ (σ.G.isConvex i)).P - generic S q (l i) * (1 * u)| ≤ r * (1 * u) :=
    le_of_tendsto_of_tendsto ((W.tendsto_rank i).sub (W.unit.const_mul _)).abs (W.unit.const_mul r) <| (near i).mono fun t k => by
      have p : 0 ≤ W.weight t := div_nonneg w0.le (by positivity)
      beta_reduce at k ⊢
      rw [← deg] at k
      rw [mul_left_comm, mul_left_comm r, ← mul_sub, abs_mul, abs_of_nonneg p, ← ((follows n).2 _).Rk_eq]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using! k) p
  rw [one_mul] at rank
  refine ⟨rank, fun s one => ?_⟩
  specialize low _ (le i) s one
  have row : l i • 𝔥 n + s • Λ (1, 1) + corner F S.g n Λ + Λ ((k * (β n + 1) : ℕ), (k * (β n + 1) : ℕ)) = l i • (F.deg (tick .one q 1) n + e n) + F.deg (Function.update S.g .slow 0) n +
      ((1 + (s + 1) / (k * (β n + 1) : ℝ)) / (j n + 1)) • F.slow.deg n + F.deg (S.L.up k) n + (s / (β n + 1 : ℝ)) • F.deg (Dir.fast.by S.L.f) n := by
    have split (a : ℝ) : Λ (a, a) = a • Λ (1, 0) + a • Λ (0, 1) := by rw [← map_smul, ← map_smul, ← map_add]; simp
    rw [← deg, corner, split 1, split, ← x, eq, show F.deg (S.L.up k) n = (k : ℝ) • F.deg (Dir.fast.by S.L.f) n by simp [Products.Lat.Leg.up, F.deg_by, mul_smul], ← y]
    push_cast; match_scalars <;> field_simp <;> ring
  rw [← dim_shift σ.Q (b := l i • 𝔥 n + s • Λ (1, 1) + corner F S.g n Λ + Λ ((k * (β n + 1) : ℕ), (k * (β n + 1) : ℕ)))
    (Set.mem_of_eq_of_mem (by rw [Prod.one_eq_mk, T.deg_diag side, T.deg_diag side, corner, corner, Nat.cast_one, Nat.cast_zero]; module)
      (add_mem (add_mem (nsmul_mem (same 1 1) s) (same 1 0)) (same (k * (β n + 1)) (k * (β n + 1))))), dim_scaled (E := h.term ν ν' Δ S M m q n (𝔥 n) 0) σ, row, ← ((follows n).2 _).Rk_eq]
  refine (mul_lt_mul_of_pos_left low w0).trans_le (le_trans (b := (generic S q (l i) + r) * u * (k * (β n + 1) : ℕ) ^ 2) (le_of_eq ?_)
    (mul_le_mul_of_nonneg_right (by linarith only [(abs_le.1 rank).1]) (sq_nonneg _)))
  rw [← val, ← unit, eq]; dsimp only; push_cast; field_simp

end FormsAsCovers.Summit.Prime.Ends.Ready
