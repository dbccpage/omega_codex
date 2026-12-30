import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.BrunnMinkowski.UniformStability
import Gln.GaussianModel.SteinbergRankThree.HodgeIndex.PointWeightCost.SharpVariety

noncomputable section

namespace SteinbergRankThree.Hodge.Minkowski
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology

variable {Ω : Lin} [Tensor Ω]

structure Scale (V : Variety Ω) where
  unit : ℝ
  pos : 0 < unit

namespace Scale
variable {V : Variety Ω} (𝓈 : Scale V) {X Y : Sys Ω} {ε η w w' C : ℝ}

def Width (X : Sys Ω) (w : ℝ) : Prop := V.Width X (w * 𝓈.unit)

def pads (η : ℝ) : Filter (Sys Ω × ℝ) := (V.pads (η * 𝓈.unit)).map fun p => (p.1, p.2 * 𝓈.unit ^ 2)

theorem width_over (h : 𝓈.Width X w) : X.Over V.const V.field := V.width_over h

theorem width_one : 𝓈.Width 1 0 := by simpa [Width] using V.width_one

theorem width_mono (h : 𝓈.Width X w) (l : w ≤ w') : 𝓈.Width X w' := V.width_mono h (mul_le_mul_of_nonneg_right l 𝓈.pos.le)

theorem width_mul (h : 𝓈.Width X w) (h' : 𝓈.Width Y w') : 𝓈.Width (X * Y) (w + w') := by simpa [Width, add_mul] using V.width_mul h h'

theorem pads_neBot (n : 0 < η) : (𝓈.pads η).NeBot := (V.pads_neBot (mul_pos n 𝓈.pos)).map _

theorem eventually_pad (n : 0 < η) : ∀ᶠ p in 𝓈.pads η, p.1.Over V.const V.field ∧ 0 < p.2 :=
  eventually_map.2 <| (V.eventually_pad (mul_pos n 𝓈.pos)).mono fun _ h => ⟨h.1, mul_pos h.2 (pow_pos 𝓈.pos 2)⟩

variable (V) in
theorem pad_width : ∃ C, ∀ 𝓈 : Scale V, ∀ η > 0, ∀ᶠ p in 𝓈.pads η, 𝓈.Width p.1 (C * η) :=
  V.pad_width.imp fun _ h 𝓈 _ n => eventually_map.2 <| (h _ (mul_pos n 𝓈.pos)).mono fun _ h => by simpa [Width, mul_assoc] using h.1

variable [Complete Ω]

def cost : ℝ := V.cost / 𝓈.unit ^ 2

theorem scale_cost_pointCodim_pos : 0 < 𝓈.cost := div_pos V.cost_pointCodim_pos (pow_pos 𝓈.pos 2)

omit [Complete Ω] in
theorem cancel (a κ : ℝ) : a / 𝓈.unit ^ 2 * (κ * 𝓈.unit ^ 2) = a * κ := by have := 𝓈.pos; field

variable (sharp : V.IsSharp)
include sharp

theorem eventually_pads_vanishingCodimGe (e : 0 < ε) : ∀ᶠ ρ : ℝ in atTop, ∀ ⦃s⦄, 0 < s → ∃ J ≥ 0, ∀ᶠ p in 𝓈.pads (ρ * s),
    V.points.VanishingCodimGe p.1 s (𝓈.cost * p.2 * s ^ 2) (J * p.2) ((1 - ε) * (𝓈.cost * p.2 * s ^ 2)) := by
  filter_upwards [(tendsto_id.atTop_mul_const 𝓈.pos).eventually (sharp.eventually_principal_vanishingCodimGe e)] with ρ h s p
  obtain ⟨J, z, h⟩ := h p
  exact ⟨J / 𝓈.unit ^ 2, by positivity, by simpa only [pads, eventually_map, cost, cancel, mul_right_comm ρ s, id] using h⟩

theorem exists_eventually_not_vanishingCodimGe (lt : 𝓈.cost < C) {l : ℝ} (z : 0 ≤ l) : ∃ δ > 0, ∀ {s η w : ℝ} {X}, 0 < s → 0 < η → V.Narrow X w δ → ∀ Λ ≥ 0,
    ∀ᶠ p in 𝓈.pads η, ¬V.points.VanishingCodimGe (p.1 * X) s (l * (C * p.2) * s ^ 2) (Λ * (C * p.2) * s ^ 2) (C * p.2 * s ^ 2) := by
  obtain ⟨δ, d, h⟩ := sharp.exists_not_vanishingCodimGe ((div_lt_iff₀ (pow_pos 𝓈.pos 2)).1 lt) z
  have e (κ : ℝ) : C * (κ * 𝓈.unit ^ 2) = C * 𝓈.unit ^ 2 * κ := by ring
  exact ⟨δ, d, fun p n x Λ z => by simpa only [pads, eventually_map, e] using h p (mul_pos n 𝓈.pos) x Λ z⟩

theorem eventually_pad_pow (e : 0 < ε) (w : 0 < η) : ∀ᶠ n : ℕ in atTop, ∀ s > 0, ∀ᶠ m in 𝓈.pads (s / n), ∀ᶠ q in 𝓈.pads (η * s),
    q.2 * s ^ 2 * (1 - ε) ≤ (q.1 * m.1 ^ n).hull V.const (q.2 * s ^ 2) :=
  (Minkowski.eventually_pad_pow sharp e w).mono fun n h s p => by
    simpa only [pads, eventually_map, div_mul_eq_mul_div, mul_pow, mul_comm (s ^ 2) (𝓈.unit ^ 2), mul_assoc] using h _ (mul_pos p 𝓈.pos)

theorem stable (e : 0 < ε) : ∃ δ > 0, ∀ 𝓈 : Scale V, ∀ θ ∈ Set.Ioc 0 δ, ∀ t > 0, ∀ Z, 𝓈.Width Z (δ * t) → ∀ᶠ p in 𝓈.pads t, ∀ᶠ q in 𝓈.pads (θ * t),
    V.Controls ε p (q.1 * Z, q.2) := by
  obtain ⟨δ, d, h⟩ := Minkowski.stable sharp e
  refine ⟨δ, d, fun 𝓈 θ m t t0 Z z => ?_⟩
  simp only [pads, eventually_map, Width, mul_assoc] at z ⊢
  have u := 𝓈.pos
  refine (h θ m _ (mul_pos t0 u) Z z).mono fun p h => h.mono fun q h N K Λ n k l => ?_
  simp only [mul_assoc q.2]
  linear_combination (norm := (apply le_of_eq; dsimp only; field)) h n k (mul_nonneg (sq_nonneg 𝓈.unit) l) / 𝓈.unit ^ 2

end Scale
end SteinbergRankThree.Hodge.Minkowski
