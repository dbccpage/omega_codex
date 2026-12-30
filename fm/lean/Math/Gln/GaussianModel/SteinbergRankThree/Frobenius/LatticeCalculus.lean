import Gln.GaussianModel.SteinbergRankThree.Frobenius.ProjectivePlane.Defs

namespace SteinbergRankThree.Frobenius
open Filter Topology

variable {p : ℕ} [Fact p.Prime] (ϖ : Unif p) (M : Type) [CommMonoid M] [MulDistribMulAction ϖ.group M]
  {C : Type} [NormedAddCommGroup C] [NormedSpace ℝ C] [PartialOrder C]

structure Graded (H : C) where
  isOpen (X : M) : IsOpen (MulAction.stabilizer ϖ.group X : Set ϖ.group)
  cls : M → C
  cls_mul (X Y) : cls (X * Y) = cls X + cls Y
  nonneg (X) : 0 ≤ cls X
  act : ϖ.group → C →L[ℝ] C
  mono (g) : Monotone (act g)
  cls_smul (g X) : cls (g • X) = act g (cls X)
  act_H (g) : act g H = ϖ.scale g • H
  interior : ∀ᶠ a in 𝓝 H, 0 ≤ a
  normal : ∃ c, ∀ (a : C) (t : ℝ), 0 ≤ a → 0 ≤ t → a ≤ t • H → ‖a‖ ≤ c * t
  nef : H ∈ closure {ξ | ∃ X, ∃ t ≥ (0 : ℝ), t • cls X = ξ}

structure Calculus (H : C) extends Graded ϖ M H where
  Pair : M → M → (ϖ.group → ℝ) → Prop
  Enters : ℝ → M → M → Prop
  pair_refl (X) : Pair X X 0
  pair_mul {X X' Y Y' w w'} : Pair X X' w → Pair Y Y' w' → Pair (X * Y) (X' * Y') (w + w')
  pair_smul {X Y w} (g : ϖ.group) : Pair X Y w → Pair (g • X) (g • Y) fun h => w (h * g)
  pair_cls {X Y w} : Pair X Y w → cls Y = cls X
  pair_weight {X Y w} : Pair X Y w → Unif.IsWeight w
  exists_moved : ∃ X Y w g, Pair X Y w ∧ w g ≠ ϖ.scale g * w 1
  enters_mono {X Y δ δ'} : Enters δ X Y → δ ≤ δ' → Enters δ' X Y
  transport {ι : Type} [Finite ι] {X Y} {N X' : ι → M} {w : ι → _} {ε : ℝ} {𝒵 : Set M} : cls X ≤ cls Y → (∀ i, Pair (X * N i) (X' i) (w i)) → 0 < ε →
    𝒵.Finite → ∃ᶠ m : ℕ in atTop, ∃ P w₀, cls P ≤ (ε * m) • H ∧ Unif.IsWeight w₀ ∧ ∀ i, ∃ Y' w', Pair (P * (Y * N i) ^ m) Y' w' ∧
      ∀ g, |w' g - m * w i g - w₀ g| ≤ ε * m * ϖ.scale g ∧ ∀ Z ∈ 𝒵, Enters ε ((g • (X' i * Z)) ^ m) (g • (Y' * Z ^ m))
  glue {X X' w} {a b δ : ℝ} : Pair X X' w → a < b → 0 < δ → ∀ᶠ m : ℕ in atTop, ∃ Y, cls Y = m • cls X ∧ ∀ k ∈ ϖ.K,
    (w k ≤ a → ∀ Z, Enters δ ((k • X' * Z) ^ m) (k • Y * Z ^ m)) ∧ (b ≤ w k → ∀ Z, Enters δ ((k • X * Z) ^ m) (k • Y * Z ^ m))

variable {ϖ M} {H : C}

structure Calculus.IsRadius (𝒦 : Calculus ϖ M H) (ρ : M → ℝ) : Prop where
  nonneg (X) : 0 ≤ ρ X
  concave (X Y) : ρ X + ρ Y ≤ ρ (X * Y)
  frobenius (X) : ρ (ϖ.S • X) = ρ X
  unipotent (a X) : ρ (ϖ.n a • X) = ρ X
  enters {X r} : r < ρ X → ∃ Z, ∃ δ > 0, ∀ᶠ m : ℕ in atTop, ∀ Y, 𝒦.Enters δ ((X * Z) ^ m) (Y * Z ^ m) → m * r ≤ ρ Y

end SteinbergRankThree.Frobenius
