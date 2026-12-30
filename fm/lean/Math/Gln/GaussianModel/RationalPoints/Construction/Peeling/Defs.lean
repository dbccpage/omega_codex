import Gln.GaussianModel.Foundations.Slopes.HarderNarasimhanSteps

noncomputable section
namespace GaussianFoundations.Points.Construction.Peel
open Filter Topology Finset
variable {α β : Type*} [Lattice α] [OrderBot α] [RankLattice α] [Lattice β] [OrderBot β] [RankLattice β]

variable (α) in
structure Deg where
  C : α → Prop
  d : α → ℝ
  bot : C ⊥
  d_bot : d ⊥ = 0
  sup {X Y} : C X → C Y → C (X ⊔ Y)
  inf {X Y} : C X → C Y → C (X ⊓ Y)
  super {X Y} : C X → C Y → d X + d Y ≤ d (X ⊔ Y) + d (X ⊓ Y)
  bdd : ∃ K, ∀ X, C X → d X ≤ K
  closed (t : ℝ) : IsClosed {X | C X ∧ t ≤ d X}

namespace Deg
variable (D : Deg α)

def hn : HarderNarasimhanLattice D.C rk D.d := .ofRank (fun x y => ⟨D.sup x y, D.inf x y, D.super x y⟩) D.bdd

def h0 (Y Y' : α) (s : ℝ) : ℝ := D.hn.h0 Y Y' s

def h1 (Y Y' : α) (s : ℝ) : ℝ := D.hn.h1 Y Y' s

structure ApproxSlopeBoundPrice (Y : α) (δ K : ℝ) : Prop where
  mem : D.C Y
  nonneg : 0 ≤ K
  le {X} : D.C X → D.d X ≤ D.d Y + δ + K * dist X Y

def Bounded (Y : α) : Prop := ∃ K, D.ApproxSlopeBoundPrice Y 0 K

structure Drops (H N : α) (s h : ℝ) : Prop where
  mem {S} : D.C S → D.C (S ⊓ N)
  le {S} : D.C S → S ≤ H → D.d S - D.d (S ⊓ N) + s * exc S N ≤ h

end Deg

abbrev Weights (α : Type*) := List (NNReal × α)

def Weights.sum (w : Weights α) (f : α → ℝ) : ℝ := List.sum (w.map fun p => p.1 * f p.2)

def Weights.WeightsInClass (w : Weights α) (C : α → Prop) : Prop := ∀ p ∈ w, C p.2

structure Point (D : Deg α) (Q : Deg β) (ε : ℝ) (φ : α → β) : Prop where
  pos : 0 < ε
  mem {Y} : D.C Y → Q.C (φ Y)
  map_inf {Y Y'} : D.C Y → D.C Y' → φ (Y ⊓ Y') = φ Y ⊓ φ Y'
  rk_eq {Y} : D.C Y → rk (φ Y) = rk (φ ⊥) + ε * rk Y
  d_eq {Y} : D.C Y → Q.d (φ Y) = Q.d (φ ⊥) + ε * D.d Y
  descent {w : Weights α} {s M : ℝ} {T} : s ≤ 0 → w.WeightsInClass D.C → (∀ S, D.C S → D.d S + s * rk S + w.sum (fun F => rk (S ⊓ F)) ≤ M) → Q.C T → φ ⊥ ≤ T →
    Q.d T - Q.d (φ ⊥) + s * (rk T - rk (φ ⊥)) + w.sum (fun F => rk (T ⊓ φ F) - rk (φ ⊥)) ≤ ε * M

variable (α) in
structure Along where
  C : α → Prop
  d : α → ℝ
  h0 : α → α → ℤ → ℝ
  inf {X Y} : C X → C Y → C (X ⊓ Y)
  small {Y Y'} : C Y → C Y' → Y ≤ Y' → Tendsto (h0 Y Y') atBot (𝓝 0)
  anti {Y} : C Y → Antitone fun a : ℕ => h0 ⊥ Y a - a * rk Y
  large {Y} : C Y → Tendsto (fun a : ℕ => h0 ⊥ Y a - a * rk Y) atTop (𝓝 (d Y))

structure Grids (X : Along α) (D : Deg α) (a : ℕ) (Q : Deg β) (H : α → β) (u : ℝ) : Prop where
  pos : 0 < u
  map_inf {Y Y'} : X.C Y → X.C Y' → H (Y ⊓ Y') = H Y ⊓ H Y'
  rk_eq {Y} : X.C Y → rk (H Y) = u * X.h0 ⊥ Y a
  out (N : ℕ) {s : Finset α} {δ : ℝ} : (∀ Y ∈ s, X.C Y) → 0 < δ → ∃ (m : ℕ) (φ : ℕ → α → β), 0 < m ∧
    (∀ k < N * m, Point D Q (u / m) (φ k) ∧ ∀ Y ∈ s, exc (H Y) (φ k Y) ≤ δ / m) ∧
    ∀ i ≤ N, ∀ Y ∈ s, ∀ Y' ∈ s, Y ≤ Y' → ∀ S ≤ H Y', (∀ k < i * m, S ≤ φ k Y) → rk S ≤ rk (H Y) + u * X.h0 Y Y' (a - i) + δ

def Windows (D : Deg α) (n q : α → ℝ) : Prop :=
  ∀ ⦃w : Weights α⦄ ⦃Y Y' : α⦄ ⦃l : ℝ⦄, w.WeightsInClass D.C → D.Bounded Y → D.Bounded Y' → Y ≤ Y' →
    (∀ S, D.C S → Y ≤ S → S ≤ Y' → D.d S - D.d Y + w.sum (fun F => rk (S ⊓ F) - rk (Y ⊓ F)) ≤ l * (rk S - rk Y)) →
      q Y' - q Y + w.sum (fun F => n (Y' ⊓ F) - n (Y ⊓ F)) ≤ l * (n Y' - n Y)

end GaussianFoundations.Points.Construction.Peel
