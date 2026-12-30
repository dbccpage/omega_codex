import Gln.GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Defs
import Gln.GaussianModel.FormsAsCovers.Bounds.Base.SemilocalRing
import Gln.GaussianModel.AllRanks.Volume.FiniteOperatorSets
noncomputable section
namespace FormsAsCovers.Summit.Prime
open GaussianFoundations GaussianFoundations.Laurent FormsAsCovers.Tuples FormsAsCovers.Bound.Base Lin.Sub MeasureTheory Filter Topology
open GaussianFoundations.TestsBoundedBy (even odd spare)
open GaussianFoundations.Galois (SubField)
variable {Ω : Lin} [Tensor Ω] [Complete Ω] [Products Ω] (k : SubField Ω) (Z : Type) [MetricSpace Z] [MeasurableSpace Z]

def valueHom {L M : Lin} [Ranked L] [Ranked M] (φ : Spec L M) : integers φ →+* Op M :=
  .mk' ⟨⟨(value φ ·), has_one.value_eq⟩, fun x y => ((has_value x.2).mul (has_value y.2)).value_eq⟩ fun x y => ((has_value x.2).add (has_value y.2)).value_eq

structure Residues where
  val : Z → Spec Ω Ω
  val_perm {ι : Type} [Finite ι] (σ g) (X : Ω.Sub ι) : val σ (perm g X) = perm g (val σ X)
  val_const {ι : Type} [Finite ι] (σ) {X : Ω.Sub ι} : k X → val σ X = X
  continuous {ι : Type} [Finite ι] (X : Ω.Sub ι) : Continuous (val · X)
  μ : Measure Z
  [prob : IsProbabilityMeasure μ]

attribute [instance] Residues.prob

namespace Residues
variable {k Z} (R : Residues k Z)

abbrev pt (σ : Z) : Bound.Base.Point k := ⟨Ω, R.val σ, R.val_perm σ, fun _ _ m => by rw [R.val_const σ m, R.val_const σ (Class.map _ m)]⟩

abbrev ring : Subring (Op Ω) := localRing ⊤ (.range R.pt)

def res (σ : Z) : R.ring →+* Op Ω := (valueHom (R.val σ)).comp (Subring.inclusion fun _ h => (mem_localRing.1 h).2 _ ⟨σ, rfl⟩)

structure Box (m : ℝ) where
  ρ : R.ring →+* Op Ω
  smul (g : Laurent.Sym) {x y} : y.1 = g • x.1 → ρ y = spare g • ρ x
  const {x} : k x.1.graph → ρ x = QuaternionForms.move even x.1
  norm_le (x) : ‖ρ x‖ ≤ ‖x.1‖
  K : ℝ → Ω.Sub Unit
  anti : Antitone K
  lies (t) : On (.range odd) (K t)
  rk_K {t} : t ∈ Set.Icc 0 m → rk (K t) = 1 - t / m
  keeps (x t) : Keeps (ρ x) (K t)
  layer (x) {s t} : 0 ≤ s → s ≤ t → t ≤ m → (t - s) / m * integral R.μ (‖R.res · x‖) ≤ exc (img (ρ x) (K s)) (K t)

def IsRow (n : ℕ) (x : R.ring) : Prop := ∃ p : Op Ω, k p.graph ∧ p * p = p ∧ n * ‖p‖ = 1 ∧ p * x = x

structure Box.Generates {R : Residues k Z} {m} (B : R.Box m) (t ε : ℝ) (n : ℕ) (x : R.ring) : Prop where
  into {s} : 0 ≤ s → n * exc (img (B.ρ x) (B.K s)) (B.K (s + t)) ≤ ε
  onto : 1 - t / m - ε ≤ n * ‖B.ρ x‖

end Residues

structure Banded (G : Type) [Group G] [TopologicalSpace G] [MulAction G Z] extends Residues k Z where
  box (m : ℕ) : toResidues.Box (m + 1)
  act : G → Op Ω →ₒ Op Ω
  act_one (x) : act 1 x = x
  act_mul (g h x) : act (g * h) x = act g (act h x)
  continuous_act (x) : Continuous (act · x)
  act_const (g) {x} : k x.graph → act g x = x
  act_mem (g) (x : toResidues.ring) : act g x ∈ toResidues.ring
  res_act (g σ x) : ‖toResidues.res (g • σ) ⟨_, act_mem g x⟩‖ = ‖toResidues.res σ x‖
  invariant (g : G) : MeasurePreserving (g • ·) μ μ
  equation (g) (M : ℕ) {t ε} : 0 < t → 0 < ε → ∃ n x, toResidues.IsRow n x ∧ ∀ m ≤ M, (box m).Generates t ε n x ∧ (box m).Generates t ε n ⟨_, act_mem g x⟩
  apart (m) {C D : Set Z} {ε} : IsClosed C → IsClosed D → Disjoint C D → 0 < ε → ∃ n x y X, toResidues.IsRow n x ∧ toResidues.IsRow n y ∧
    (∀ σ ∈ C, 1 ≤ n * ‖toResidues.res σ x‖) ∧ (∀ σ ∈ D, 1 ≤ n * ‖toResidues.res σ y‖) ∧ (∀ a, Keeps ((box m).ρ a) X) ∧
    n * exc ((box m).ρ x).range X ≤ ε ∧ n * rk (img ((box m).ρ y) X) ≤ ε

end FormsAsCovers.Summit.Prime
