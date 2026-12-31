import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.GenericMatrix
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.ExactRegularisation.AlmostIsomorphisms
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Robustness.Ranks.RowFunctor

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
namespace FormsAsCovers.Summit.Robustness.Exact
open CategoryTheory RamanujanBound RamanujanBound.Axes Transport Finset
open Transport.Frame (rowsOf irreg)
open FormsAsCovers.Shear (sec)
open scoped ENNReal

variable {G B S : Type} [AddCommGroup G] [DecidableEq G] [Ring B] [SetLike S B] [AddSubgroupClass S B] {𝒜 : G → S} [GradedRing 𝒜] {r : ℕ}
  {𝔸 : Axes 𝒜 r} {R : Type} [Ring R] [BigLength R] [Gauged R] {ι κ : Type} [Fintype κ]
local notation "ℓ" => Gauged.gauge (R := R)

variable (𝒜) in
structure Sites extends Rate.Moves 𝒜 .univ where
  consts : Subring B
  zero (c : consts) : c.1 ∈ 𝒜 0
  units (μ : Type) [Fintype μ] [DecidableEq μ] [Nonempty μ] : Nonempty (Matrix μ μ ℚ →+* consts)
  even {ι : Type} [Finite ι] (s : ι → B) : (∀ i, ∃ g, s i ∈ 𝒜 g) → ∃ θ : constsˣ, ∀ i, θ.1.1 * s i * θ⁻¹.1.1 = map (s i)
  odd {ι : Type} [Finite ι] (s : ι → consts) : ∃ θ : constsˣ, ∀ i x, Commute (θ.1.1 * s i * θ⁻¹.1.1) (map x)

def Sites.free (𝒮 : Sites 𝒜) : Subring B := .closure (𝒮.consts ∪ .center B)

abbrev Rel (M : ι → GrMod 𝒜 (ModuleCat.{0} R)) := ∀ a, Submodule R (∀ i, (M i).obj a)

def tot (M : ι → GrMod 𝒜 (ModuleCat.{0} R)) (a b : G) (s : B) : (∀ i, (M i).obj a) →ₗ[R] ∀ i, (M i).obj b := .piMap fun i => ((M i).act a b s).hom

section
variable {M : ι → GrMod 𝒜 (ModuleCat.{0} R)}

def defect (T : Rel M) (a b : G) (s : B) : ℝ≥0∞ := mapsToDefect ℓ (fun i => ((M i).act a b s).hom) (T a) (T b)

def ratio (T : Rel M) (c a b : G) (σ q : B) : ℝ≥0∞ := ℓ ((T a).comap (tot M c a σ)) ((T b).comap (tot M c b q))

def Sites.Keeps (𝒮 : Sites 𝒜) (T : Rel M) : Prop := ∀ a (c : 𝒮.consts), T a ≤ (T a).comap (tot M a a c)
end

structure Plan where
  w : ℝ
  (steps rows : Finset ℝ)
  coef : ℝ → ℝ
  C : ℕ
  pos : 0 < w
  le : w ≤ 1 / 4
  steps_mem : ∀ t ∈ steps, t ∈ Set.Ioc 0 (w / 2)
  rational : ∀ t ∈ steps, ∃ q : ℚ, q = t
  rational_rows : ∀ t ∈ rows, ∃ q : ℚ, q = t
  rows_mem : ∀ t ∈ rows, t ∈ Set.Icc 0 (w / 2)

variable [Module ℝ G] (p : Plan) (h : G)

structure Plan.Letters (A : FormsAsCovers.Language.Rich 𝔸) (ζ : ℝ) (τ : ℝ → B) (w : ℝ → κ → B) : Prop where
  narrow : ∀ t ∈ p.steps, τ t ∈ 𝒜 (t • ζ • h)
  gen : ∀ t ∈ p.steps, ∃ e, Dom A (t • h) e ∧ Generates 𝒜 r (t • h) e ((τ t * ·) '' (Set.center B ∩ 𝒜 (t • (1 - ζ) • h))) (w t)

structure Plan.Follows [Fintype ι] (γ : G → ℝ≥0∞) (ω : G → G → B → ℝ≥0∞) {M N : ι → GrMod 𝒜 (ModuleCat.{0} R)} (T : Rel M) (U : Rel N) : Prop where
  ratio {c a b : G} {σ q : B} {x : ℝ≥0∞} : σ ∈ 𝒜 (a - c) → q ∈ 𝒜 (b - c) →
    (∀ t ∈ p.rows, ratio T (c + t • h) (a + t • h) (b + t • h) σ q ≤ x ∧ ω (c + t • h) (a + t • h) σ ≤ x) → ratio U c a b σ q ≤ p.C * x
  graph {a : G} {x : ℝ≥0∞} : (∀ t ∈ p.rows, γ (a + t • h) ≤ x) → ∀ i, projectionDefect ℓ i (U a) ≤ p.C * Fintype.card ι * x

structure Plan.Smoothed (A : FormsAsCovers.Language.Rich 𝔸) (ε : ℝ) (Q E : 𝔸.Mod R) : Prop where
  regular {g : G} : Dom A (p.w • h) g → irreg E g ≤ ε
  chi (a : G) : Q.obj.chi a = ∑ t ∈ p.rows, p.coef t * E.obj.chi (a + t • h)
  size : size h E ≤ p.C * size h Q
  loss (g : G) (s : B) : loss h g s E ≤ p.C * loss h g s Q
  kill (y : Axes.Form 𝒜) : sec y.cen y.g Q = 0 → sec y.cen y.g E = 0

end FormsAsCovers.Summit.Robustness.Exact
