import Gln.GaussianModel.SteinbergForms.FilledFibre.Cells.JetInvariance
import Gln.GaussianModel.SteinbergForms.FilledFibre.Schwarz.Main
import Gln.GaussianModel.SteinbergForms.FilledFibre.FractionOperators.FractionConstruction

noncomputable section
namespace SteinbergForms.Filling.Cells
open GaussianFoundations Maass RankTwoForms ValuedField Filter Set Topology MeasureTheory MulOpposite SteinbergForms.Leaf SteinbergForms.Leaf.Setting
open SteinbergRankThree (Bop AdicField)
open SteinbergRankThree.Bop
open SteinbergRankThree.Datum (ℓ)
open scoped NNReal Pointwise MatrixGroups
variable [SteinbergRankThree.Datum] {σ : Scale} {K : Lin} [Tensor K] [ValuedField K] [AdicField σ K] {m : ℕ} {Γ G κ : Type} [Group Γ] [Group G]
  [TopologicalSpace G] [MeasureSpace G] {L L' : Setting K (m + 1) Γ G} {P : CellParameters G} {S : Shape} {D : Discs S} {Z T : Set Site} {μ s e : ℝ}
  {x : G × Pt (m + 1)} {Y : Set (Pt (m + 1))}

structure Clear (W : Finset (Fin 2 × (Fin (m + 1) → ℚ_[ℓ]))) (B : Set (Pt (m + 1))) : Prop where
  bounded : Leaf.Bounded B
  off : ∃ c > 0, ∀ z ∈ B, ∀ l ∈ W, c ≤ z.wall l.1 l.2

def above (A : Leaf.Annulus) (B : Set (Pt (m + 1))) : Set (Pt (m + 1)) := {z ∈ B | z.base ∈ A.set 0}

structure Cell.Reads (c : Cell L P D Z μ x) (s r e : ℝ) (u : Bop K) : Prop where
  «on» : u.On Z
  radius : r ∈ Ioc 0 D.outer
  taylor {φ t} : Tamed P D x.2 t φ → c.read φ = 0 → Low φ (x.1 • P.leaves.supp) (S.tube x.2 (s - P.loss) r) (t + s - 5 * P.loss)
  cauchy {φ : L.Fun} {t} : φ.Near (P.ball x.2 S.wide) (fun _ => pw t) → Low φ (x.1 • P.leaves.core) (S.tube x.2 s r) t → Deep (t - (1 - e) * s) (u * c.read φ)

theorem Cell.reads (c : Cell L P D Z μ x) {F} (h : Fits P S Y F) (i : x.2 ∈ Y) : c.Reads P.depth D.inner P.err c.core :=
  ⟨c.on_core, ⟨D.inner_pos, D.inner_le⟩, fun k e => by simpa [e] using c.low_sub h i k, c.deep_core_near h i⟩

theorem Cell.exists_reads (c : Cell L P D Z μ x) {F} (h : Fits P S Y F) (i : x.2 ∈ Y) (o : D.outer = S.wide) (l : e ∈ Ico P.err 1) :
    ∃ u, Deep 0 u ∧ (c.jets - u).rank ≤ 2 * (m + 1 : ℕ) * (P.err + e) * μ ∧ ∀ s ∈ Icc (2 * P.loss) P.depth, c.Reads s (D.radius P s) e u := by
  obtain ⟨u, a, d, r, H⟩ := c.coarse_core o ⟨P.err_mem.1.trans_le l.1, l.2⟩ l.1
  refine ⟨u, d, r, fun s j => ?_⟩
  have p : s ∈ Icc 0 P.depth := ⟨by linarith [j.1, P.loss_pos], j.2⟩
  obtain ⟨x, y⟩ := D.radius_mem p
  exact ⟨a, ⟨D.inner_pos.trans_le x, o ▸ y⟩,
    fun k e => by simpa [e] using c.coarse_sub h i o j (k.near.mono .rfl fun _ _ => negPower_anti (by grw [j.2])) (o ▸ k.outer),
    c.deep_near h i d (sub_le_self _ (mul_nonneg (sub_pos.2 l.2).le p.1)) y fun _ => H p⟩

structure Weighted (T : Set Site) (Y : Set (Pt (m + 1))) (C θ : ℝ) (φ : κ → L.Fun) (w : κ → Pt (m + 1) → ℝ≥0) : Prop where
  sites : L.sites ⊆ T
  «on» (k) : (φ k).On T
  isSection (k) : (φ k).IsSection Y θ
  le (k) : (φ k).IsBoundedByPow univ Y (w k)
  slow (k) : Potential.Slow Y (w k)
  bdd (k) : ∀ z ∈ Y, w k z ≤ pw (-C)

structure IsCentre (S : Shape) (A A' : Leaf.Annulus) (y : Pt (m + 1) → Roots ℂ_[ℓ]) : Prop where
  cases : y = (·.base) ∨ ∃ c, y = fun _ => c
  near {z : Pt (m + 1)} : z.base ∈ A.set 0 → ‖z.base - y z‖ ≤ S.wide
  mem {z : Pt (m + 1)} {b} : z.base ∈ A.set 0 → ‖b - y z‖ ≤ S.wide → b ∈ A'.set 0

variable (L L' P D T) in
structure Twin (B : Set (Pt (m + 1))) (A : Leaf.Annulus) (y : Pt (m + 1) → Roots ℂ_[ℓ]) (Ψ : Pt (m + 1) → ℝ≥0) (μ s : ℝ) where
  κ : Type
  [fintype : Fintype κ]
  fst : κ → L.Fun
  snd : κ → L'.Fun
  coef : κ → Bop K
  (w w' : κ → Pt (m + 1) → ℝ≥0)
  (C θ : ℝ)
  A' : Leaf.Annulus
  toG_eq : L'.toG = L.toG
  toSL_eq : L'.toSL = L.toSL
  centre : IsCentre S A A' y
  left : Weighted T (above A B) C θ fst w
  right : Weighted T (above A' B) C θ snd w'
  deep_coef (k) : Deep 0 (coef k)
  nonneg : 0 ≤ θ + C
  deep : ∀ z ∈ above A B, pw (θ - C) ≤ pw (P.depth + 2) * Ψ z
  le (k) (γ : SL(m + 1, ℚ_[ℓ])) : ∀ z ∈ above A B, ∀ z' ∈ above A' B, apart (γ • z) z' ≤ P.radius →
    (‖z'.base - y z‖ ≤ S.wide → w k z * w' k z' ≤ pw (-D.rise) * Ψ z) ∧
    (‖z'.base - y z‖ ≤ D.outer → w k z * w' k z' ≤ Ψ z ∧ (z.base ∉ A.set μ → w k z * w' k z' ≤ pw s * Ψ z))

attribute [instance] Twin.fintype

variable (L S) in
def Matches (F : Finset Γ) (x x' : G × Pt (m + 1)) : Prop := ∃ γ ∈ F, x'.1 = L.toG γ * x.1 ∧ apart (L.toSL γ • x.2) x'.2 ≤ S.wide

def Shape.ball (S : Shape) (z : Pt (m + 1)) (r : ℝ) : Set (Pt (m + 1)) := {z' | apart z z' ≤ S.wide ∧ ‖z'.base - z.base‖ ≤ r}

namespace Twin
variable {B : Set (Pt (m + 1))} {A : Leaf.Annulus} {y : Pt (m + 1) → Roots ℂ_[ℓ]} {Ψ : Pt (m + 1) → ℝ≥0} (Φ : Twin L L' P D T B A y Ψ μ s) (g : Equiv.Perm Site) (F : Finset Γ) (r : ℝ)

def Listed {v : Leaf.Vertex m} {V} {X : L.Listing v V} {d e π} (R : X.Jets d T e π) : Prop := (∀ k, L.left e (Φ.fst k) = Φ.fst k) ∧
  ∀ j, ∃ x', Matches L S F (X.point j) x' ∧ x'.1 • P.leaves.supp ⊆ L'.window ∧ ‖x'.2.base - y (X.point j).2‖ ≤ r ∧ ∃ Z ⊆ T, ∃ ρ e u,
    ∃ c : Cell L' P D Z ρ x', c.Reads s r e u ∧ ∑ k, g • c.read (Φ.snd k) * ((R j).read (Φ.fst k) * Φ.coef k) = 0

structure LowAt (U : Set G) (δ : ℝ) (x x' : G × Pt (m + 1)) (r₁ t : ℝ) : Prop where
  left {Z : Set Site} {ρ e : ℝ} {u} (c : Cell L' P D Z ρ x') : Z ⊆ T → c.Reads s r e u →
    Low (∑ k, op (g • (u * c.read (Φ.snd k)) * Φ.coef k) • Φ.fst k) (x.1 • U) (S.ball x.2 r₁) (t + e * s - δ)
  right {D₁ : Discs S} {Z : Set Site} {ρ e : ℝ} {u} (c : Cell L P D₁ Z ρ x) : Z ⊆ T → c.Reads s r₁ e u → (∀ b, ‖b - x.2.base‖ ≤ S.wide → b ∈ A.set 0) →
    Low (∑ k, op (g • (u * c.read (Φ.fst k) * Φ.coef k)) • Φ.snd k) (x'.1 • U) (S.ball x'.2 r) (t + e * s - δ)

def Vanishes (Y : Set (Pt (m + 1))) (U : Set G) (δ : ℝ) : Prop := ∀ x x', x.2 ∈ Y → x.1 • P.leaves.supp ⊆ L.window → Matches L S F x x' →
  ∀ r₁ ∈ Ioc 0 S.wide, ∀ t, (∀ z ∈ P.ball x.2 r₁, z.base ∈ A.set 0 ∧ ‖x'.2.base - y z‖ ≤ r ∧ Ψ z ≤ pw t) → Φ.LowAt g r U δ x x' r₁ t

end Twin
end SteinbergForms.Filling.Cells
