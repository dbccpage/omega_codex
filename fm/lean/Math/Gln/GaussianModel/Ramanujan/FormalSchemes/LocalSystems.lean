import Gln.GaussianModel.Ramanujan.FormalSchemes.Charts.TaylorSeries
import Gln.GaussianModel.Ramanujan.FormalSchemes.RankRings.Defs

namespace RamanujanBound.Formal.Space
open TopologicalSpace Filter Topology TensorProduct
variable {k : Type} [Field k] {p : ℕ} (𝔛 : Space k p) (R : Type) [Ring R]

structure LocalSystem where
  move : 𝔛.Z → 𝔛.Z → Rˣ
  move_mul (x : 𝔛.Z) : ∀ᶠ y in 𝓝 x, ∀ᶠ z in 𝓝 y, move x y * move y z = move x z

variable [Fact p.Prime] [CharP k p] [IsAlgClosed k]

instance : CharP 𝔛.Series p := charP_of_injective_algebraMap (algebraMap k _).injective p

abbrev SeriesOver : Type := MvPowerSeries (Fin 𝔛.d) R

variable [Algebra k R]

noncomputable abbrev scalar : 𝔛.Series →+* 𝔛.SeriesOver R := MvPowerSeries.map (algebraMap k R)

def sums (n : ℤ) (x : 𝔛.Z) : AddSubmonoid (𝔛.Z → 𝔛.SeriesOver R) :=
  .closure {G | ∃ r f, 𝔛.IsGerm n x f ∧ G = fun y => .C r * 𝔛.scalar R (f y)}

variable {R} in
def IsGermOver (n : ℤ) (x : 𝔛.Z) (F : 𝔛.Z → 𝔛.SeriesOver R) : Prop := ∀ m : ℕ, ∃ G ∈ 𝔛.sums R n x, ∀ᶠ y in 𝓝 x, m ≤ (F y - G y).order

variable {𝔛 R}

def LocalSystem.IsRow (𝒱 : 𝔛.LocalSystem R) (n : ℤ) (F : 𝔛.Z → 𝔛.SeriesOver R) : Prop :=
  ∀ x, 𝔛.IsGermOver n x fun y => F y * .C (𝒱.move x y)⁻¹.val

def LocalSystem.IsColumn (𝒱 : 𝔛.LocalSystem R) (n : ℤ) (F : 𝔛.Z → 𝔛.SeriesOver R) : Prop :=
  ∀ x, 𝔛.IsGermOver n x fun y => .C (𝒱.move x y).val * F y

variable (𝔛)

structure Frame where
  (e m : ℕ)
  pos : 0 < e
  s : 𝔛.O ⊤
  y : Fin 𝔛.d → 𝔛.O ⊤
  s_mem : s ∈ 𝔛.deg ⊤ e
  y_mem (i : Fin 𝔛.d) : y i ∈ 𝔛.deg ⊤ e
  independent (x : 𝔛.Z) (φ : (Fin 𝔛.d → Fin p) → 𝔛.Series) :
    ∑ α, φ α ^ p * 𝔛.taylor x (∏ i, y i ^ (α i : ℕ) * s ^ (p - α i)) = 0 → φ = 0
  span {n : ℤ} {x : 𝔛.Z} {F : 𝔛.Z → 𝔛.Series} : 𝔛.IsGerm (p * n) x F → ∃ G : (Fin 𝔛.d → Fin p) → 𝔛.Z → 𝔛.Series,
    (∀ α, 𝔛.IsGerm (n + m * e) x (G α)) ∧
      ∀ᶠ z in 𝓝 x, 𝔛.taylor z s ^ (p * (m + 𝔛.d)) * F z = ∑ α, G α z ^ p * 𝔛.taylor z (∏ i, y i ^ (α i : ℕ) * s ^ (p - α i))

structure Full : Prop where
  generates (x : 𝔛.Z) : ∀ᶠ n : ℕ in atTop, ∃ f ∈ 𝔛.deg ⊤ n, 𝔛.ev (Opens.mem_top x) f ≠ 0
  separates {x y : 𝔛.Z} : x ≠ y → ∃ n : ℕ, ∃ f ∈ 𝔛.deg ⊤ n, 𝔛.ev (Opens.mem_top x) f ≠ 0 ∧ 𝔛.ev (Opens.mem_top y) f = 0
  exists_frame (x : 𝔛.Z) : ∃ F : 𝔛.Frame, 𝔛.ev (Opens.mem_top x) F.s ≠ 0

end RamanujanBound.Formal.Space
