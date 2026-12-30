import Gln.Motives.AbelianVarieties.CompactMetricGroups

noncomputable section
namespace ShtukaTheory.Positive.Cover
open AbelianMotives MeasureTheory Set Matrix

structure CompositumGroupData (G₀ : QGroup) (Γ : Type) [Group Γ] where
  G : QGroup
  φ : G →* G₀
  continuous : Continuous φ
  κ : G →* Γ
  isOpen_ker : IsOpen (κ.ker : Set G)
  E : ℝ
  two_le : 2 ≤ E

namespace CompositumGroupData
variable {G₀ : QGroup} {Γ : Type} [Group Γ] (L : CompositumGroupData G₀ Γ)

def Near (r : ℝ) (z y : Z L.G) : Prop := |z.t - y.t| < r ∧ dist (L.φ z.g) (L.φ y.g) < r ∧ L.κ z.g = L.κ y.g

def thick (r : ℝ) (U : Set (Z L.G)) : Set (Z L.G) := {z | ∃ y ∈ U, L.Near r z y}

structure Over (a b : ℝ) (U : Set (Z L.G)) : Prop where
  measurable : MeasurableSet U
  mem : ∀ z ∈ U, z.t ∈ Icc a b

def Plain (U : Set (Z L.G)) : Prop := ∀ z ∈ U, ∀ y ∈ U, L.κ z.g = L.κ y.g

def unit : ℝ := L.G.haar.real L.κ.ker

def period (p : Nat.Primes) (ξ : ℝ) : Set (Z L.G) := {z | z.t ∈ Ico ξ (ξ + logPrime p)}

end CompositumGroupData

def HasCoords (G : QGroup) : Prop := ∃ (n : ℕ) (c : G → Fin n → ℝ) (C : NNReal), LipschitzWith C c ∧ AntilipschitzWith C c

structure URep (G : QGroup) where
  ι : Type
  [fintype : Fintype ι]
  [decEq : DecidableEq ι]
  σ : G →* Matrix ι ι ℂ
  continuous : Continuous σ
  inv (g) : σ g⁻¹ = (σ g)ᴴ

attribute [instance] URep.fintype URep.decEq

def Embeds {G : QGroup} (r : URep G) : Prop :=
  ∃ C, LipschitzWith C (fun g i j => r.σ g i j) ∧ AntilipschitzWith C fun g i j => r.σ g i j

end ShtukaTheory.Positive.Cover
