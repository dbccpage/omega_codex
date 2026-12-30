import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.Tube
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.Trivialisation
import Gln.GaussianModel.SteinbergForms.Leaf.LabelledFunctions.Defs

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {n : ℕ} [NeZero n] {Γ G : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G]

variable (G) in
structure Support (ε : ℝ) where
  (supp core step : Set G)
  isOpen_supp : IsOpen supp
  finite : volume supp ≠ ⊤
  isCompact_core : IsCompact core
  one_mem_core : 1 ∈ core
  inv_core : core⁻¹ = core
  isOpen_step : IsOpen step
  one_mem_step : 1 ∈ step
  inv_step : step⁻¹ = step
  subset : step * step * (core * step) ⊆ supp
  le_core : (1 - ε) * volume.real supp ≤ volume.real core

variable (G) in
structure CellParameters where
  (depth loss err radius : ℝ)
  loss_pos : 0 < loss
  loss_le : 2 * loss ≤ depth
  err_mem : err ∈ Ioo 0 1
  radius_pos : 0 < radius
  leaves : Support G err

structure Shape where
  level : ℕ
  (thick wide : ℝ)

def thin : Filter Shape := (atTop.curry ((𝓝[>] 0).curry atTop)).map fun p : ℕ × ℝ × ℕ => ⟨p.1, p.2.1, (ℓ : ℝ) ^ (-p.2.2 : ℝ)⟩

structure Discs (S : Shape) where
  (outer inner rise : ℝ)
  inner_pos : 0 < inner
  inner_le : inner ≤ outer
  outer_le : outer ≤ S.wide
  inner_lt : inner < S.wide
  rise_nonneg : 0 ≤ rise

def Discs.order {S : Shape} (D : Discs S) (P : CellParameters G) : ℝ := (D.rise + P.depth) / Real.logb ℓ (S.wide / D.inner)

def Discs.radius {S : Shape} (D : Discs S) (P : CellParameters G) (t : ℝ) : ℝ := S.wide * (D.inner / S.wide) ^ (t / P.depth)

def Discs.weight {S : Shape} (D : Discs S) (w : ℝ) (z z' : Pt n) : ℝ≥0 := max 1 (‖z'.base - z.base‖₊ / D.outer.toNNReal) ^ w

def CellParameters.ball (P : CellParameters G) (z : Pt n) (r : ℝ) : Set (Pt n) := {z' | apart z z' ≤ P.radius ∧ ‖z'.base - z.base‖ ≤ r}

def Shape.tube (S : Shape) (z : Pt n) (t r : ℝ) : Set (Pt n) := {z' ∈ shell S.level z (t / S.thick) | ‖z'.base - z.base‖ ≤ r}

def Shape.tubeAt (S : Shape) (y : Roots ℂ_[ℓ]) (z : Pt n) (t r : ℝ) : Set (Pt n) := {z' ∈ shell S.level z (t / S.thick) | ‖z'.base - y‖ ≤ r}

structure Fits (P : CellParameters G) (S : Shape) (Y : Set (Pt n)) (F : Set SL(n, ℚ_[ℓ])) : Prop where
  thick_pos : 0 < S.thick
  wide_pos : 0 < S.wide
  small : ∀ z ∈ Y, ∀ s, ∀ z' ∈ shell S.level z s, apart z z' ≤ P.radius
  move : ∀ γ ∈ F, ∀ z' ∈ Y, ∀ z, apart z' (γ • z) ≤ S.wide → ∀ t ∈ Icc 0 P.depth,
    shell S.level z' ((t + P.loss) / S.thick) ⊆ γ • shell S.level z (t / S.thick)
  symm : ∀ z ∈ Y, ∀ z' ∈ S.tube z P.depth S.wide, ∀ w, apart z w ≤ S.wide → w ∈ shell S.level z' ((P.depth - P.loss) / S.thick)

structure Cell (L : Setting K n Γ G) (P : CellParameters G) {S : Shape} (D : Discs S) (Z : Set Site) (μ : ℝ) (x : G × Pt n) where
  read : L.Fun →ₗ[(Bop K)ᵐᵒᵖ] Bop K
  (jets core : Bop K)
  lift : L.Fun
  proj_jets : IsProj jets
  proj_core : IsProj core
  on_jets : jets.On Z
  on_core : core.On Z
  on_lift : lift.On Z
  on_read {T φ} : Z ⊆ T → Setting.Fun.On T φ → (read φ).On T
  read_left {c : Bop K} (φ) : c.On Zᶜ → read (L.left c φ) = c * read φ
  jets_read (φ) : jets * read φ = read φ
  core_jets : core * jets = core
  jets_core : jets * core = core
  rank_jets : jets.rank = μ
  rank_margin : (jets - core).rank ≤ 2 * n * P.err * μ
  read_lift : read lift = jets
  analytic (Y) : lift.Analytic Y
  lift_le : lift.IsBoundedByPow univ {z | apart x.2 z ≤ P.radius} fun z => pw (-(3 * P.loss)) * D.weight (D.order P) x.2 z
  core_le : (op core • lift).IsBoundedByPow univ {z | apart x.2 z ≤ P.radius} fun z => pw (-(3 * P.loss)) * D.weight ((1 - P.err) * D.order P) x.2 z
  deep {φ : L.Fun} {t} : φ.IsBoundedByPow (x.1 • P.leaves.supp) (S.tube x.2 P.loss D.outer) (fun _ => pw t) → Deep t (read φ)
  deep_core {φ : L.Fun} {t} : φ.Analytic (P.ball x.2 S.wide) → φ.IsBoundedByPow (x.1 • P.leaves.core) (S.tube x.2 P.depth D.inner) (fun _ => pw t) →
    Deep (t - (1 - P.err) * P.depth) (core * read φ)
  taylor {φ : L.Fun} {t} : φ.Analytic (P.ball x.2 S.wide) → φ.IsBoundedByPow univ (P.ball x.2 D.outer) (fun _ => pw t) →
    φ.IsBoundedByPow univ (P.ball x.2 S.wide) (fun _ => pw (t - D.rise)) →
    (φ - op (read φ) • lift).IsBoundedByPow (x.1 • P.leaves.supp) (S.tube x.2 (P.depth - P.loss) D.inner) fun _ => pw (t + P.depth - 5 * P.loss)
  coarse_taylor {φ : L.Fun} {s t} : D.outer = S.wide → s ∈ Icc (2 * P.loss) P.depth → φ.Analytic (P.ball x.2 S.wide) →
    φ.IsBoundedByPow univ (P.ball x.2 S.wide) (fun _ => pw t) →
    (φ - op (read φ) • lift).IsBoundedByPow (x.1 • P.leaves.supp) (S.tube x.2 (s - P.loss) (D.radius P s)) fun _ => pw (t + s - 5 * P.loss)
  coarse_core {e} : D.outer = S.wide → e ∈ Ioo 0 1 → P.err ≤ e → ∃ m : Bop K, m.On Z ∧ Deep 0 m ∧ (jets - m).rank ≤ 2 * n * (P.err + e) * μ ∧
    ∀ {φ : L.Fun} {s t}, s ∈ Icc 0 P.depth → φ.Analytic (P.ball x.2 S.wide) → φ.IsBoundedByPow (x.1 • P.leaves.core) (S.tube x.2 s (D.radius P s)) (fun _ => pw t) →
      Deep (t - (1 - e) * s) (m * read φ)

variable {L : Setting K n Γ G} {S : Shape}

structure Tamed (P : CellParameters G) (D : Discs S) (z : Pt n) (t : ℝ) (φ : L.Fun) : Prop where
  near : φ.Near (P.ball z S.wide) fun _ => pw (t + P.depth)
  outer : φ.IsBoundedByPow univ (P.ball z D.outer) fun _ => pw t
  wide : φ.IsBoundedByPow univ (P.ball z S.wide) fun _ => pw (t - D.rise)

variable (L) in
structure CellJets (P : CellParameters G) (D : Discs S) (Z : Set Site) (Y : Set (Pt n)) where
  rank : ℝ
  rank_mem : rank ∈ Ioc 0 1
  cell (x : {x : G × Pt n // x.1 • P.leaves.supp ⊆ L.window ∧ x.2 ∈ Y}) : Cell L P D Z rank x
  presented {R : Set Site} {φ : L.Fun} {X : Type} (x : X → _) (θ : ℝ) : R.Infinite → Disjoint L.sites R →
    (∀ j, Deep 0 ((cell (x j)).read φ)) → Stage.Presented R θ (2 * n * P.err * rank) fun j => (cell (x j)).read φ

end SteinbergForms.Filling.Cells
